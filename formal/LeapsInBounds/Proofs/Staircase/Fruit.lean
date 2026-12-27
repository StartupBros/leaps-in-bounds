module
public meta import Lean.Elab.Term
namespace Flowers.Data
public meta section
open Lean
def bin (n k:Nat):Nat:= Id.run do
 if n < k then return 0
 let mut v:= 1
 for i in [0:min k (n-k)] do v:= v*(n-i)/(i+1)
 return v
def cat (i:Nat):= bin (2*i) i/(i+1)
def unit (c i j:Nat):=
 let l:= if c==1 then 1 else 0
 let h:= if c==2 then 1 else 0
 bin (2*(i+j)+h+l) (2*i+h) * cat (i+h) * cat (j+l)
def mask (n:Nat):= (1 <<< n) - 1
def propose (bits stride levels:Nat):Array Nat:= Id.run do
 let b:= bits*stride
 let mut T:Array Nat:= #[0,0,0,0]
 for d in [0:levels] do
   let limit:= mask (b*(d+1))
   let e:= ((mask bits*T[0]!) <<< b) &&& limit
   let mut e2:= e
   let mut v:= 1
   for _ in [0:5] do
     v:= (v*(e2+1)) &&& limit
     e2:= (e2*e2) &&& limit
   let v2:= (v*v) &&& limit
   let x:= (v2*((((T[1]! + (1 <<< (bits*28))) <<< b)+e) &&& limit)) &&& limit
   let y:= (v2*((T[2]! <<< b) &&& limit)) &&& limit
   for c in [0:3] do
     let mut outer:= 0
     for s in [0:d+1] do
       let i:= d-s
       let mut inner:= 0
       for t in [0:s+1] do
         let j:= s-t
         let m:= mask (b*(t+1))
         inner:= (unit c i j + (y &&& m)*inner) &&& m
       let m:= mask (b*(s+1))
       outer:= (inner + (x &&& m)*outer) &&& m
     T:= T.set! c ((outer*(if c==0 then v else v2)) &&& limit)
   T:= T.set! 3 v
 return T
elab "fruit% " b:num s:num n:num:term => do
 let r:= propose b.getNat s.getNat n.getNat
 return toExpr (r[0]!,r[1]!,r[2]!,r[3]!)
