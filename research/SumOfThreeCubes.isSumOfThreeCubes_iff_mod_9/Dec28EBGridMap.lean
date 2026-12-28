import Dec28EBGrid

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {S : Type*} [CommRing S]

def emap (f : R →+* S) : E R →+* E S where
  toFun a := ⟨f a.re,f a.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

def vmap (f : R →+* S) (U : Vec R) : Vec S := ⟨f U.r,f U.s,f U.t⟩

variable (f : R →+* S)

theorem vmap_N (n : R) (U : Vec R) : f (N n U)=N (f n) (vmap f U) := by
  simp [N,vmap,map_ofNat]

theorem vmap_mul (n : R) (U V : Vec R) :
    vmap f (mul n U V)=mul (f n) (vmap f U) (vmap f V) := by
  apply Vec.ext <;> simp [vmap,mul]

theorem vmap_factor (n : R) (B : Vec (E R)) :
    vmap f (factor n B)=factor (f n) (vmap (emap f) B) := by
  apply Vec.ext <;> simp [vmap,factor,norm_eq,pol,emap,map_ofNat]

theorem vmap_sc (m z : R) :
    vmap f (sc m (thetaSub z))=sc (f m) (thetaSub (f z)) := by
  apply Vec.ext <;> simp [vmap,sc,thetaSub]

theorem put_map (n : R) : emap f (put n)=put (f n) := by
  simp [emap,put]

theorem pair_map (x y : R) : emap f ⟨x,y⟩=⟨f x,f y⟩ := rfl

variable {n m x y z : R} {A : Vec R} {B : Vec (E R)}

theorem images (h : Lift (f n) (f m) (vmap f A) (vmap (emap f) B) (f x) (f y) (f z)) :
    vmap f (mul n A (factor n B))=vmap f (sc m (thetaSub z)) ∧
    emap f (N (put n) B)=emap f ⟨m*x,m*y⟩ ∧ f (N n A)=f (m*(x+y)) := by
  rw [vmap_mul,vmap_factor,vmap_sc,vmap_N,vmap_N,put_map,pair_map,map_mul,map_mul,map_mul,map_add]
  exact ⟨h.row,h.col,h.balance⟩

theorem Lift.map (h : Lift n m A B x y z) :
    Lift (f n) (f m) (vmap f A) (vmap (emap f) B) (f x) (f y) (f z) := by
  constructor
  · rw [←vmap_factor,←vmap_mul,←vmap_sc,h.row]
  · rw [←put_map,←vmap_N,h.col,pair_map,map_mul,map_mul]
  rw [←vmap_N,h.balance,map_mul,map_add]

theorem Full.map (h : Full n m) : Full (f n) (f m) := by
  obtain ⟨U,V,a,b,c,hh,e⟩ := h
  exact ⟨_,_,_,_,_,hh.map f,by simpa using congrArg f e⟩

#print axioms Full.map

end ThreeCubesResearch.FixedGrid
