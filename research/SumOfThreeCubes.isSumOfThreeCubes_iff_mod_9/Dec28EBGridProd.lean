import Dec28EBGridMap

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {S : Type*} [CommRing S]

def prodV (U : Vec R) (V : Vec S) : Vec (R × S) := ⟨(U.r,V.r),(U.s,V.s),(U.t,V.t)⟩

def prodE (u : E R) (v : E S) : E (R × S) := ⟨(u.re,v.re),(u.im,v.im)⟩

def prodVE (U : Vec (E R)) (V : Vec (E S)) : Vec (E (R × S)) :=
  ⟨prodE U.r V.r,prodE U.s V.s,prodE U.t V.t⟩

private theorem prodVec {U V : Vec (R × S)}
    (h : vmap (RingHom.fst R S) U=vmap (RingHom.fst R S) V)
    (j : vmap (RingHom.snd R S) U=vmap (RingHom.snd R S) V) : U=V :=
  Vec.ext (Prod.ext (congrArg Vec.r h) (congrArg Vec.r j))
    (Prod.ext (congrArg Vec.s h) (congrArg Vec.s j))
    (Prod.ext (congrArg Vec.t h) (congrArg Vec.t j))

private theorem prodPair {a b : E (R × S)}
    (h : emap (RingHom.fst R S) a=emap (RingHom.fst R S) b)
    (j : emap (RingHom.snd R S) a=emap (RingHom.snd R S) b) : a=b :=
  QuadraticAlgebra.ext (Prod.ext (congrArg re h) (congrArg re j))
    (Prod.ext (congrArg im h) (congrArg im j))

theorem Full.prod {n m : R} {p q : S} (h : Full n m) (j : Full p q) :
    Full (n,p) (m,q) := by
  obtain ⟨A,B,x,y,z,u,e⟩ := h
  obtain ⟨C,D,l,r,s,v,f⟩ := j
  let U := prodV A C
  let V := prodVE B D
  obtain ⟨a,b,c⟩ := images (RingHom.fst R S) (n:=(n,p)) (m:=(m,q)) (A:=U) (B:=V)
    (x:=(x,l)) (y:=(y,r)) (z:=(z,s)) u
  obtain ⟨d,g,i⟩ := images (RingHom.snd R S) (n:=(n,p)) (m:=(m,q)) (A:=U) (B:=V)
    (x:=(x,l)) (y:=(y,r)) (z:=(z,s)) v
  exact ⟨U,V,(x,l),(y,r),(z,s),⟨prodVec a d,prodPair b g,Prod.ext c i⟩,Prod.ext e f⟩

#print axioms Full.prod

end ThreeCubesResearch.FixedGrid
