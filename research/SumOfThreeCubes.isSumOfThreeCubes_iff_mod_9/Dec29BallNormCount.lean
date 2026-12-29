import Dec29BallNormThin
import Dec29BallNormPermute

/-! The rescaled integral model counts the whole bounded part with multiplicities. -/
namespace ThreeCubesResearch.BallNorm

open Module

theorem rescale {R : Type*} [CommRing R] (r v t c : R) :
    (1+t^3)*(3*r)^3+(1+3*v)^3-(1+9*c) =
    9*(v+3*(v^2+v^3+(1+t^3)*r^3)-c) := by ring

variable {O A k : Type*} [CommRing O] [Nontrivial O] [CommRing A]
    [Field k] [CharP k 3] [Algebra O A] [Algebra O k] [Free O A]

theorem bounded {r v H : A} {a c t : O}
    (ht : 1+algebraMap O k t≠0)
    (h : Algebra.adjoin O ({r,v} : Set A)=⊤)
    (hp : (1+algebraMap O A t)*r+algebraMap O A a+3*H=0)
    (hs : v+3*(v^2+v^3+(1+algebraMap O A t^3)*r^3)=algebraMap O A c) :
    finrank O A ≤ 1 := by
  let B := TensorProduct O k A
  let f : A →ₐ[O] B := Algebra.TensorProduct.includeRight
  have he (x : O) : f (algebraMap O A x) =
      algebraMap k B (algebraMap O k x) :=
    (f.commutes x).trans (IsScalarTower.algebraMap_apply O k B x)
  have hc : (3:B)=0 := by
    have hz : (3:k)=0 := by simpa using CharP.cast_eq_zero k 3
    rw [← show algebraMap k B (3:k) = 3 from map_ofNat _ 3,hz,map_zero]
  have h1 := congrArg f hp
  have h2 := congrArg f hs
  simp only [map_add,map_mul,he,map_zero,map_one,map_ofNat,hc,zero_mul,add_zero] at h1 h2
  apply thin (k:=k) h _ ⟨algebraMap O k c,h2⟩
  let t' := 1+algebraMap O k t
  let a' := algebraMap O k a
  refine ⟨t'⁻¹ * (-a'),?_⟩
  have hh : algebraMap k B t' * f r = -algebraMap k B a' := by
    rw [show algebraMap k B t'=1+algebraMap k B (algebraMap O k t) by
      simp [t']]
    exact eq_neg_of_add_eq_zero_left h1
  change f r = _
  rw [map_mul,map_neg,← hh,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul]

theorem degree {D m b a : ℕ} (hD : D=b+a) (hb : b≤1)
    (ha : 3 ∣ a) (hu : ¬3 ∣ D*m) : b=1 ∧ D%3=1 ∧ ¬ 3 ∣ m := by
  have he : ¬3 ∣ D := fun h => hu (dvd_mul_of_dvd_left h m)
  exact ⟨by omega,by omega,fun h => hu (dvd_mul_of_dvd_right h D)⟩

#print axioms rescale
#print axioms bounded
#print axioms degree

end ThreeCubesResearch.BallNorm
