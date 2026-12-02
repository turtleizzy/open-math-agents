import UniformRichmondCurve
import UniformEndpoints
import RichmondLocalCoverage
import RichmondAtNine
import UniformLocalDirections

/-! Tangent-value transport through the permutations and powers occurring
at a Richmond endpoint. -/
namespace ThreeCubesResearch.UniformRichmond
open CubicPath TangentPencil TangentLifts UniformEndpoints UniformFiberBezout UniformPrimeProgressions

def Value {R : Type*} [CommRing R] (n : R) (P : Point R) (v : R) : Prop :=
  ∃ U : Point R, CubicPath.mix n P U=0 ∧ U 3=0 ∧ third n P U 3=v

theorem admitted {n e : ℤ} {P : Point ℤ} {g m : ℕ} :
    Admits n P g e m ↔ Value (n:ZMod m) (reduce m P) ((g:ZMod m)*(e:ZMod m)) := Iff.rfl

theorem refl_value {R : Type*} [CommRing R] {n z : R} {P : Point R} (i : Fin 3)
    (h : Value n P z) : Value n (UniformEndpoints.refl i P) z := by
  obtain ⟨U,ht,h0,hd⟩ := h
  refine ⟨UniformEndpoints.refl i U,?_,?_,?_⟩
  · fin_cases i <;> simp [CubicPath.mix,UniformEndpoints.refl] at * <;> linear_combination ht
  · fin_cases i <;> exact h0
  · fin_cases i <;> simp [third,surface,CubicPath.mix,UniformEndpoints.refl,h0] at * <;> linear_combination hd

theorem rho_value {R : Type*} [CommRing R] {n z : R} {P : Point R} (o : Bool)
    (h : Value n P z) : Value n (rho o P) z := by
  obtain ⟨U,ht,h0,hd⟩ := h
  refine ⟨rho o U,?_,?_,?_⟩
  · cases o <;> simp [CubicPath.mix,rho] at * <;> linear_combination ht
  · cases o <;> exact h0
  · cases o <;> simp [third,surface,CubicPath.mix,rho,h0] at * <;> linear_combination hd

theorem scale_value {R : Type*} [CommRing R] {n z : R} {P : Point R}
    (a t : R) (h : Value n P z) : Value n (scale a P) (a*t^3*z) := by
  obtain ⟨U,ht,h0,hd⟩ := h
  refine ⟨scale t U,?_,by simp [scale,h0],?_⟩
  · simp only [CubicPath.mix,scale] at ht ⊢
    linear_combination a^2*t*ht
  · simp only [third,surface,CubicPath.mix,scale] at hd ⊢
    linear_combination a*t^3*hd

theorem field {p : ℕ} [Fact p.Prime] (hp : p≠3) (k n : ZMod p) {d l r : ZMod p}
    (hd : d≠0) (hl : l≠0) (hr : r≠0) :
    ∃ s : ZMod p, s≠0 ∧ curve d k s 1 3≠0 ∧
      Value n (scale l (curve d k s 1)) (r*s^18) := by
  have p3 : (3:ZMod p)≠0 := fun h => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out (p:=p.Prime))
    Nat.prime_three).1 ((CharP.cast_eq_zero_iff _ p 3).1 h))
  let t : ZMod p := 3*r/(d*l)
  have ht : t≠0 := div_ne_zero (mul_ne_zero p3 hr) (mul_ne_zero hd hl)
  obtain ⟨s,x,y,z,hs,hn,hv,he⟩ := RichmondLocalCoverage.every_prime_except_three hp k t ht
  let H := s^6-k*s^3+k^2
  change 3*s^2*H≠0 at hn
  have full : (curve d k s 1) 3≠0 := by
    change d*1*s^2*(s^6-k*1^3*s^3+(k*1^3)^2)≠0
    simpa [H,hd,hs] using (show H≠0 from (mul_ne_zero_iff.1 hn).2)
  refine ⟨s,hs,full,?_⟩
  let u : Point (ZMod p) := ![x,y,z,0]
  have tx : CubicPath.mix n (curve d k s 1) u=0 := by
    simpa [CubicPath.mix,curve,u,RichmondLocalCoverage.rich] using hv
  have tc : third n (curve d k s 1) u 3=d*s^2*H*(x^3+y^3+z^3) := by
    simp [third,surface,curve,u,H]; ring
  have hr' : l*(d*s^2*H*(x^3+y^3+z^3))=r := by
    change 3*s^2*H*(x^3+y^3+z^3)=3*r/(d*l) at he
    have he' := (eq_div_iff (mul_ne_zero hd hl)).1 he
    apply mul_left_cancel₀ p3
    linear_combination he'
  have v := scale_value l (s^6) (show Value n (curve d k s 1) _ from ⟨u,tx,rfl,tc⟩)
  convert v using 1 <;> linear_combination -s^18*hr'

#print axioms field
end ThreeCubesResearch.UniformRichmond
