module

namespace ThreeCubesResearch.SplitCubicSmall

/- A positive base-2^64 Kronecker encoding. The largest coefficient before
reduction is at most 120^8 in the Cartier calculation at p = 13. -/
@[expose] public def digit (x i : Nat) : Nat := (x >>> (64*i)) &&& (2^64-1)
@[expose] public def branch (p a c : Nat) : Nat :=
  let h := (a <<< 192)+(1 <<< 64)+c
  let g := h^3
  (List.range 10).foldl (fun s i =>
    s+(((if i=0 then 114 else 0)+p-(digit g i)%p)%p <<< (64*i))) 0

@[expose] public def ins (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys)::(ins x ys).map (y::·)
@[expose] public def permute : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (permute xs).flatMap (ins x)
@[expose] public def perms : List (List Nat) := permute [0,1,2,3,4]
@[expose] public def oddInv (l : List Nat) : Bool :=
  (l.zipIdx.foldl (fun s (x,i) => s+(l.drop (i+1)).countP (· < x)) 0)%2 == 1

/-- Determinant of the 5 by 5 Cartier block minus the target trace in F_p. -/
@[expose] public def det (p a c tr : Nat) : Nat :=
  let f := (branch p a c)^(2*(p-1)/3)
  let t := fun i j => ((digit f ((i+1)*p-1-j))%p+p-(if i=j then tr else 0))%p
  (perms.foldl (fun z perm =>
    z+(if oddInv perm then p-1 else 1)*
      (perm.zipIdx.foldl (fun v (j,i) => v*t i j) 1)) 0)%p

/- Arithmetic in F_p[θ] with θ³=114. -/
@[expose] public def enc (p u v w : Nat) : Nat := u%p + p*(v%p) + p^2*(w%p)
@[expose] public def lin (p a b c : Nat) : Nat :=
  enc p ((a%p)+b*(c%p)) ((a/p%p)+b*(c/p%p)) ((a/p^2)+b*(c/p^2))
@[expose] public def mul (p a b : Nat) : Nat :=
  let u:=a%p; let v:=a/p%p; let w:=a/p^2
  let U:=b%p; let V:=b/p%p; let W:=b/p^2
  enc p (u*U+114*(v*W+w*V)) (u*V+v*U+114*w*W) (u*W+v*V+w*U)
@[expose] public def cube (p x : Nat) := mul p x (mul p x x)

@[expose] public def roots (p a c : Nat) : List Nat :=
  (List.range (p^3)).filter fun x => lin p (lin p c 1 x) a (cube p x) == p

/-- Evaluate the monic cubic of b at x using its trace and norm coefficients. -/
@[expose] public def minimal (p b x : Nat) : Nat :=
  let u:=b%p; let v:=b/p%p; let w:=b/p^2
  let tr:=(3*u)%p
  let mid:=(3*(u*u+p-(114*v*w)%p))%p
  let norm:=(u^3+114*v^3+114^2*w^3+p-(3*114*u*v*w)%p)%p
  lin p (lin p (lin p ((p-norm)%p) mid x) (p-tr) (mul p x x)) 1 (cube p x)

@[expose] public def powBits (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,acc => acc
  | s+1,x,n,acc => powBits p s (mul p x x) (n/2) (if n%2=1 then mul p acc x else acc)

@[expose] public def character (p b x : Nat) :=
  powBits p 12 (minimal p b x) ((p^3-1)/3) 1

@[expose] public def possible (p tr a c : Nat) : Bool :=
  if det p a c tr != 0 then false else
    match roots p a c with
    | [x,y,z] => character p y x == character p z x &&
                  character p x y == character p z y &&
                  character p x z == character p y z
    | _ => false

public theorem seven (a : Fin 6) (c : Fin 7) :
    possible 7 6 (a.val+1) c.val = false := by
  revert a c
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
public theorem thirteen (a : Fin 12) (c : Fin 13) :
    possible 13 5 (a.val+1) c.val = false := by
  revert a c
  decide +kernel

#print axioms seven
#print axioms thirteen

end ThreeCubesResearch.SplitCubicSmall
