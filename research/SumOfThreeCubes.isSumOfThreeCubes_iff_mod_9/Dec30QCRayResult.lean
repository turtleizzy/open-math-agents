import Dec30QCRayPolys

/-! The polynomial resultant remains nonzero in the residue fields at denominator primes. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

open Polynomial
noncomputable section

def barrier {K : Type*} [CommRing K] (a b d : K) := resultant (pe a b d) (pg a b d) 6 6

theorem barrier_map {K L : Type*} [CommRing K] [CommRing L] (a b d : K)
    (f : K →+* L) : f (barrier a b d) = barrier (f a) (f b) (f d) := by
  rw [barrier,←resultant_map_map,pe_map,pg_map,barrier]

section
variable {K : Type*} [Field K] {a b d : K}

theorem barrier_ne_split (h3 : (3:K) ≠ 0) (ha : a≠0) (hb : b≠0) (hd : d≠0)
    (e : a^3+b^3+d^3=0) (h : (pe a b d).Splits) : barrier a b d ≠ 0 := by
  have z : a+b≠0 := by
    intro u
    apply pow_ne_zero 3 hd
    linear_combination e-(a^2-a*b+b^2)*u
  have n := pe_degree a b d z
  have p : pe a b d ≠ 0 := by intro f;rw [f,natDegree_zero] at n;omega
  have g := resultant_eq_prod_eval (pe a b d) (pg a b d) 6 (pg_deg _ _ _) h
  rw [n] at g
  rw [barrier,g]
  apply mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr p))
  apply Multiset.prod_ne_zero
  intro m
  obtain ⟨t,ht,eq⟩ := Multiset.mem_map.mp m
  rw [pg_eval] at eq
  have v : (pe a b d).eval t=0 := (mem_roots p).mp ht
  rw [pe_eval] at v
  exact polar_nonzero h3 ha hb hd e v eq

theorem barrier_ne (h3 : (3:K) ≠ 0) (ha : a≠0) (hb : b≠0) (hd : d≠0)
    (e : a^3+b^3+d^3=0) : barrier a b d ≠ 0 := by
  let L := SplittingField (pe a b d)
  let f := algebraMap K L
  have h : ((pe a b d).map f).Splits := SplittingField.splits _
  rw [pe_map] at h
  have lift {x : K} (g : x ≠ 0) : f x ≠ 0 := by
    intro l
    exact g (f.injective (l.trans (map_zero f).symm))
  have z3 : (3:L) ≠ 0 := by
    have z := lift h3
    rw [show (3:K)=1+1+1 by ring,map_add,map_add,map_one,show (1+1+1:L)=3 by ring] at z
    exact z
  have z : f a ^ 3 + f b ^ 3 + f d ^ 3=0 := by simpa using congrArg f e
  intro u
  exact barrier_ne_split z3 (lift ha) (lift hb) (lift hd) z h
    (by rw [←barrier_map,u,map_zero])

end
end

#print axioms barrier_ne

end Kit

end ThreeCubesResearch.QC
