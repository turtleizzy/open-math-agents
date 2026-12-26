import Dec26RationalReciprocity

/-! A primary factor without rotating by ω. This treats all levels and
all denominators when one of the chosen two numerators is a unit at three
and the other is divisible by three. -/

namespace ThreeCubesResearch.TripleReciprocity
open EisensteinResidual QuadraticAlgebra CubicLocal DyadicNorm
open InertResidualFactors EisensteinCube

def plain (a b : ℤ) : Eis := ⟨a,b⟩

theorem norm_plain (a b : ℤ) : (plain a b).norm = a^2-a*b+b^2 := norm_formula _

lemma unit_plain {a b : ℤ} (ha : ¬3∣a) (hb : 3∣b) : ¬3∣(plain a b).norm := by
  rw [norm_plain,←norm_factor]
  exact norm_three (fun h => ha (by simpa using dvd_sub h hb))

lemma cancel_scales {D r s L : ℤ} (hr : r ≠ 0)
    (eq : r^3*L=D*s^3) : ∃ d t : ℤ, d ∣ D ∧ L=d*t^3 := by
  obtain ⟨g,u,v,hu,hv,co⟩ := remove_gcd hr s
  have ng : g ≠ 0 := fun e => hr (by rw [hu,e,zero_mul])
  have nu : u ≠ 0 := fun e => hr (by rw [hu,e,mul_zero])
  have hp : u^3*L=D*v^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ng)
    rw [hu,hv] at eq
    linear_combination eq
  have cp : IsCoprime (u^3) (v^3) := co.pow_left.pow_right
  obtain ⟨d,hd⟩ := cp.dvd_of_dvd_mul_right (show u^3 ∣ D*v^3 from ⟨L,hp.symm⟩)
  refine ⟨d,v,⟨u^3,by rw [hd,mul_comm]⟩,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 nu)
  rw [hd] at hp
  linear_combination hp

lemma plain_primitive {l : List ℕ} {a b D t : ℤ}
    (ha : ¬3∣a) (hb : 3∣b) (co : IsCoprime a b)
    (nz : D ≠ 0) (eq : a^3+b^3=D*t^3) (r : Regular l (plain a b))
    (good : InertSymbol.Cubic l D) : Balanced l (plain a b) := by
  have h3 := unit_plain ha hb
  have hc : IsCoprime (plain a b) (star (plain a b)) := by
    apply conjugates_coprime co
    exact Int.prime_three.coprime_iff_not_dvd.mpr (by rw [norm_plain] at h3; exact h3)
  have hs : ¬3∣a+b := fun h => ha (by simpa using dvd_sub h hb)
  have cp : IsCoprime (plain a b).norm (a+b) := by
    rw [norm_plain]
    exact (sum_coprime co hs).symm
  have he : (plain a b).norm*(a+b)=D*t^3 := by
    rw [norm_plain,←norm_factor,sum_factor,eq]
  apply RelativeNorm.reduce nz hc h3 hb cp he r
  intro p hp hd hq
  have n0 : p%3≠0 := by
    intro ho
    have dv : (3:ℤ)∣(p:ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero ho
    exact h3 (dvd_trans dv hq)
  have n2 : p%3≠2 := by
    intro ho
    rw [norm_plain] at hq
    exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (inert_coprime hp ho co) hq
  exact ⟨by omega,good p hp (by omega) hd⟩

theorem unrotated {n t a b z : ℤ} {l : List ℕ}
    (ha : ¬3∣a) (hb : 3∣b) (ht : t≠0) (eq : a^3+b^3+z^3=n*t^3)
    (hl : ∀ q∈l, Nat.Prime q) (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n)
    (cop : IsCoprime n (a^2-a*b+b^2)) : Balanced l (plain a b) := by
  have na : a ≠ 0 := fun e => ha (e.symm ▸ dvd_zero _)
  obtain ⟨g,u,v,hu,hv,co⟩ := remove_gcd ht z
  obtain ⟨h,x,y,hx,hy,hco⟩ := remove_gcd na b
  have nh : h≠0 := fun e => na (by rw [hx,e,zero_mul])
  have nx : ¬3∣x := fun dx => ha (by rw [hx]; exact dvd_mul_of_dvd_right dx _)
  have dy : 3∣y := (Int.prime_three.dvd_or_dvd (hy ▸ hb : 3∣h*y)).resolve_left
    (fun dh => ha (by rw [hx]; exact dvd_mul_of_dvd_left dh _))
  have hmul : h^3*(x^3+y^3)=(n*u^3-v^3)*g^3 := by
    rw [hu,hv,hx,hy] at eq
    linear_combination eq
  obtain ⟨d,w,dd,de⟩ := cancel_scales nh hmul
  have nd : d ≠ 0 := by
    intro d0
    have h0 : (3:ℤ)∣x^3+y^3 := by rw [de,d0,zero_mul];exact dvd_zero _
    exact nx (Int.prime_three.dvd_of_dvd_pow (by
      simpa using dvd_sub h0 (dvd_pow dy (by decide : (3:ℕ)≠0)) : (3:ℤ)∣x^3))
  let P : Eis := ⟨h,0⟩
  have ep : plain a b=P*plain x y := by ext <;> simp [plain,P,hx,hy]
  rw [←norm_plain] at cop
  have r := regular hl hn cop
  have rp : P.norm∣(plain a b).norm := by rw [ep,map_mul];exact dvd_mul_right _ _
  have rx : (plain x y).norm∣(plain a b).norm := by rw [ep,map_mul];exact dvd_mul_left _ _
  have good : InertSymbol.Cubic l d := fun q hq sq dq => coefficient co hn q hq sq (dvd_trans dq dd)
  rw [ep]
  exact (scalar_balanced (r.of_dvd rp) rfl).mul (plain_primitive nx dy hco nd de (r.of_dvd rx) good)

#print axioms unrotated

end ThreeCubesResearch.TripleReciprocity
