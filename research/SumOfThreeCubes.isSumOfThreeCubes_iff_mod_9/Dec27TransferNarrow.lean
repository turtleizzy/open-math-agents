import Dec27TransferFixed
import Dec27TransferPrimitive

/-! Good factors close to the positive real direction and trivial modulo the prescribed modulus. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b y : ℤ} {B : Eis}

theorem lift_x_large (r : Range b P M) {L : ℤ} (hl : L≠0) (H : ℤ) :
    ∃ x : ℤ, x ≡ 1 [ZMOD M] ∧ H<x ∧ ∀ p : ℕ, p.Prime → P<p → (p:ℤ)∣L →
      ¬ (p:ℤ) ∣ (D b ⟨x,y⟩ B).norm := by
  obtain ⟨x,hx,hh⟩ := lift_x r (g:=1) (Or.inl rfl) 1 y B L hl
  have hm : 0<(M:ℤ) := by exact_mod_cast r.pos
  obtain ⟨z,hz,gt⟩ := large_lift x ((M:ℤ)*L^2) H (by positivity)
  rw [one_mul] at hx
  refine ⟨z,(hz.of_mul_right _).trans hx,gt,?_⟩
  intro p hp hg dp
  have hre : Rel p ⟨z,y⟩ ⟨x,y⟩ :=
    ⟨hz.of_dvd (dvd_mul_of_dvd_right (dvd_pow dp (by decide)) _),Int.ModEq.refl _⟩
  exact mt (hre.D (Rel.refl B) b).norm.dvd_iff.mp (hh p hp hg dp)

theorem narrow_coordinates (hy : 0<y) (b : ℤ) (B : Eis) {c : ℤ} (hc : 1≤c) :
    ∃ H : ℤ, ∀ x : ℤ, H<x →
      0<(D b ⟨x,y⟩ B).im ∧ c*(D b ⟨x,y⟩ B).im ≤ (D b ⟨x,y⟩ B).re := by
  let U := uConst b B y
  let V := vConst b B
  refine ⟨max (max y V) (max (3*c*y) (-(U+c*V))),?_⟩
  intro x hx
  have hh : 0<x-y := by omega
  have h1 : 1≤3*y*(x-y) := by
    have h : 0<3*y*(x-y) := by positivity
    omega
  have h2 : 0<x := by omega
  have h3 : 1≤x-3*c*y := by omega
  have h4 : -(U+c*V) < x := by omega
  rw [real_D,imag_D]
  change 0<3*y*x^2-3*y^2*x-V ∧ c*(3*y*x^2-3*y^2*x-V)≤x^3-3*y^2*x+U
  constructor
  · have h5 : V<x := by omega
    linarith [mul_le_mul_of_nonneg_right h1 h2.le]
  have hx2 : x≤x^2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg x)
  have h6 := mul_nonneg (by omega : 0≤c-1) (by positivity : 0≤3*y^2*x)
  linarith

theorem narrow_primitive (r : Range b P M) {c : ℤ} (hc : 1≤c) :
    ∃ V : Eis, Good b P V.norm ∧ Primitive V ∧ Rel M V 1 ∧ 0<V.im ∧ c*V.im≤V.re := by
  let B : Eis := ⟨M,0⟩
  have hm : 0<(M:ℤ) := by exact_mod_cast r.pos
  have nb : B.norm≠0 := by rw [norm_formula];simp [B,r.pos.ne']
  obtain ⟨y,hy,gt⟩ := large_lift 0 M |b*(M:ℤ)^3| hm
  have yp := (abs_nonneg _).trans_lt gt
  have yc : y≤y^3 := by
    nlinarith [mul_nonneg (show 0≤y^2-1 by nlinarith) yp.le]
  have nl : bad b B y≠0 := by
    simp only [bad,B,sub_zero,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero]
    obtain ⟨lo,hi⟩ := abs_lt.mp gt
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  obtain ⟨H,h⟩ := narrow_coordinates yp b B hc
  obtain ⟨x,hx,hg,hp⟩ := lift_x_large (B:=B) (y:=y) r
    (mul_ne_zero (mul_ne_zero (by decide : (-27:ℤ)≠0) nl) nb) H
  let V := D b ⟨x,y⟩ B
  have hb : Rel M B 0 := ⟨Int.modEq_zero_iff_dvd.mpr (dvd_refl _),Int.ModEq.refl _⟩
  have ha : Rel M ⟨x,y⟩ 1 := ⟨hx,hy⟩
  have he : Rel M V 1 := by simpa [D,V] using ha.D hb b
  have hn : V.norm ≡ 1 [ZMOD M] := by simpa using he.norm
  have g := support (g:=1) r ((Free.one P).congr r hn) (by simp [V]) hp
  refine ⟨V,g,primitive_of_coords ?_ (g.free 3 Nat.prime_three (by have := r.seven;omega)),he,h x hg⟩
  apply CRSplit.coprime_of_prime
  intro p pr dr di
  have dn : (p:ℤ)∣V.norm := by
    rw [norm_formula]
    exact dvd_add (dvd_sub (dvd_pow dr (by decide)) (dvd_mul_of_dvd_left dr _))
      (dvd_pow di (by decide))
  apply hp p pr (g.prime p pr dn).1 _ dn
  apply dvd_mul_of_dvd_left
  rw [←bad_eq]
  apply res_dvd (x:=x)
  · rw [←real_D];exact dr
  · rw [←imag_D];exact di

theorem narrow (r : Range b P M) {c : ℤ} (hc : 1≤c) :
    ∃ V : Eis, Good b P V.norm ∧ Rel M V 1 ∧ 0<V.im ∧ c*V.im≤V.re := by
  obtain ⟨V,g,_,e⟩ := narrow_primitive r hc
  exact ⟨V,g,e⟩

#print axioms narrow_primitive

#print axioms narrow

end ThreeCubesResearch.ResidualTransfer
