import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! The local target restriction for an integral tangent at a flex, including the two
    split primes with no ordinary boundary residue. -/
namespace ThreeCubesResearch.FlexTangentLevel

private theorem pair_cancel {h b c y z : ℤ} (cop : IsCoprime h c)
    (hf : h∣b^3+c^3) (ht : h∣b^2*y+c^2*z) : h∣y^3+z^3 := by
  obtain ⟨i,j,bez⟩ := (cop.pow_right : IsCoprime h (c^6))
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := ht
  let k := ((b^2*y)^2-b^2*y*c^2*z+(c^2*z)^2)*t+(c^3-b^3)*y^3*s
  have hk : c^6*(y^3+z^3)=h*k := by
    dsimp [k]
    linear_combination ((b^2*y)^2-b^2*y*c^2*z+(c^2*z)^2)*ht+(c^3-b^3)*y^3*hs
  refine ⟨i*(y^3+z^3)+j*k,?_⟩
  linear_combination -(y^3+z^3)*bez+j*hk

theorem level {p n A B C x y z : ℤ} (hp : Prime p) (pc : IsCoprime p C)
    (pa : p∣A) (src : A^3+B^3+C^3=n*p^3)
    (tan : A^2*x+B^2*y+C^2*z=n*p^2) (out : x^3+y^3+z^3=n) :
    p∣n-x^3 ∧ (p∣n → p^3∣n) := by
  obtain ⟨a,rfl⟩ := pa
  have hf3 : p^3∣B^3+C^3 := ⟨n-a^3,by linear_combination src⟩
  have hp3 : p∣p^3 := ⟨p^2,by ring⟩
  have ht1 : p∣B^2*y+C^2*z := ⟨p*(n-a^2*x),by linear_combination tan⟩
  have pair := pair_cancel pc (dvd_trans hp3 hf3) ht1
  have hn : n-x^3=y^3+z^3 := by linear_combination -out
  rw [hn]
  refine ⟨pair,?_⟩
  intro pn
  have px3 : p∣x^3 := by
    have pz := dvd_sub pn pair
    rwa [show n-(y^3+z^3)=x^3 by linear_combination -out] at pz
  obtain ⟨nx,hnx⟩ := pn
  obtain ⟨xx,hxx⟩ := hp.dvd_of_dvd_pow px3
  have ht3 : p^3∣B^2*y+C^2*z := ⟨nx-a^2*xx,by rw [hnx,hxx] at tan; linear_combination tan⟩
  have pair3 := pair_cancel (pc.pow_left : IsCoprime (p^3) C) hf3 ht3
  obtain ⟨t,ht⟩ := pair3
  refine ⟨xx^3+t,?_⟩
  rw [hxx] at out
  linear_combination -out+ht

private theorem pair_polar {h b c y z : ℤ} (cop : IsCoprime h c)
    (hf : h∣b^3+c^3) (ht : h∣b^2*y+c^2*z) : h∣b*y^2+c*z^2 := by
  obtain ⟨i,j,bez⟩ := (cop.pow_right : IsCoprime h (c^3))
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := ht
  let k := b*y^2*s+(c^2*z-b^2*y)*t
  have hk : c^3*(b*y^2+c*z^2)=h*k := by
    dsimp [k]
    linear_combination b*y^2*hs+(c^2*z-b^2*y)*ht
  refine ⟨i*(b*y^2+c*z^2)+j*k,?_⟩
  linear_combination -(b*y^2+c*z^2)*bez+j*hk

/-- The two linear relations are the Vieta identities when the other two intersections
    of a line have reciprocal parameters in pℤ (repeated roots are allowed). -/
theorem chord_level {p n a b c x y z s t : ℤ} (hp : Prime p) (pc : IsCoprime p c)
    (out : x^3+y^3+z^3=n)
    (kv : (p*a)^2*x+b^2*y+c^2*z= -p*(s+t)*((p*a)*x^2+b*y^2+c*z^2))
    (fv : (p*a)^3+b^3+c^3=3*p^2*s*t*((p*a)*x^2+b*y^2+c*z^2)) :
    p∣n-x^3 ∧ (p∣n → p^3∣n) := by
  let h := (p*a)*x^2+b*y^2+c*z^2
  change (p*a)^2*x+b^2*y+c^2*z= -p*(s+t)*h at kv
  change (p*a)^3+b^3+c^3=3*p^2*s*t*h at fv
  have f2 : p^2∣b^3+c^3 := ⟨3*s*t*h-p*a^3,by linear_combination fv⟩
  have k1 : p∣b^2*y+c^2*z := ⟨-(s+t)*h-p*a^2*x,by linear_combination kv⟩
  have f1 := dvd_trans (show p∣p^2 from ⟨p,by ring⟩) f2
  have hz1 := pair_cancel pc f1 k1
  have eq : n-x^3=y^3+z^3 := by linear_combination -out
  rw [eq]
  refine ⟨hz1,?_⟩
  intro hn
  have px3 : p∣x^3 := by
    have e := dvd_sub hn hz1
    rwa [show n-(y^3+z^3)=x^3 by linear_combination -out] at e
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow px3
  obtain ⟨v,hv⟩ := pair_polar pc f1 k1
  have h1 : h=p*(a*x^2+v) := by dsimp [h]; linear_combination hv
  have f3 : p^3∣b^3+c^3 := ⟨3*s*t*(a*x^2+v)-a^3,by rw [h1] at fv; linear_combination fv⟩
  have k2 : p^2∣b^2*y+c^2*z := ⟨-(s+t)*(a*x^2+v)-a^2*x,by rw [h1] at kv; linear_combination kv⟩
  obtain ⟨w,hw⟩ := pair_polar (cop := (pc.pow_left : IsCoprime (p^2) c)) f2 k2
  have h2 : h=p^2*(p*a*u^2+w) := by
    dsimp [h]
    rw [hu]
    linear_combination hw
  have k3 : p^3∣b^2*y+c^2*z := ⟨-(s+t)*(p*a*u^2+w)-a^2*u,by
    rw [h2,hu] at kv
    linear_combination kv⟩
  obtain ⟨l,hl⟩ := pair_cancel (pc.pow_left : IsCoprime (p^3) c) f3 k3
  refine ⟨u^3+l,?_⟩
  rw [hu] at out
  linear_combination -out+hl

set_option maxRecDepth 16000
theorem seven : ∀ a b c : ZMod 7, a^3+b^3+c^3=0 → a*b*c=0 := by decide
theorem thirteen : ∀ a b c : ZMod 13, a^3+b^3+c^3=0 → a*b*c=0 := by decide

#print axioms level
#print axioms chord_level
#print axioms seven
#print axioms thirteen
end ThreeCubesResearch.FlexTangentLevel
