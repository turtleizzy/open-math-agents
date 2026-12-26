import Dec26PellChart
import Dec26PellSlope

/-! A restriction on fixed-cofactor rational curves. Both the field
of constants and the degrees of the functions are unrestricted. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

variable [CharZero K]
variable {F : Type*} [Field F] [CharZero F] [Algebra K[X] F] [IsFractionRing K[X] F]

theorem four_slope (s : ℚ) : 4*s^3≠1 := by
  intro h
  have hs : s≠0 := by intro he; rw [he] at h; norm_num at h
  obtain ⟨b,hb⟩ := twice_cube (N:=1) (b:=1/s) (by push_cast; field_simp; linear_combination -h)
  omega

theorem last_constant {a d L B N G : K} (hl : 2*L=3*(d-3*a^2))
    (hb : 4*B=3*(a^2-d)^2) (hn : N= -2*a^3) (hG : G+N^2=(d-3*a^2)^2*d)
    (hb' : B=3*L^2) : G=0 ∨ G=8*L^3 := by
  have hh : (a^2-d+2*L)*(a^2-d-2*L)=0 := by
    apply mul_left_cancel₀ (by norm_num : (3:K)≠0)
    linear_combination 4*hb'-hb
  rw [hn] at hG
  rcases mul_eq_zero.mp hh with h|h
  · left
    have hd : d=4*a^2 := by
      apply mul_left_cancel₀ (by norm_num : (2:K)≠0)
      linear_combination h-hl
    rw [hd] at hG
    linear_combination hG
  · right
    have hd : d=5*a^2/2 := by linear_combination -(h+hl)/4
    have he : L= -3*a^2/4 := by linear_combination (hl-3*h)/8
    rw [hd] at hG
    rw [he]
    linear_combination hG

theorem tail_phase {s e j D B G c L : ℚ} {N : ℤ} {W : K[X]}
    (hN : N ≠ 0) (he : e ≠ 0) (hD : D ≠ 0)
    (hd' : 3*D=4*s^3-1) (hl : D*L= -2*s^2*e)
    (hb : D*(B+L^2)=4*s*e^2) (hg' : 3*D*G=e^2*(12*j-4*e))
    (hk : 3*B*D^2 = 4*s*(s^3-1)*e^2)
    (hc : IsCoprime u v) (hg : 0 < max u.natDegree v.natDegree)
    (hW : binary u v 6 (sextic (L:K) (N:K) B (G:K)) = C (c:K)*W^2) :
    ((s=0 ∨ s=1) ∧ 3*j=e) ∨ (2*s= -1 ∧ (3*j=e ∨ 3*j= -2*e) ∧ ∃ b : ℤ, N=2*b^3) := by
  by_cases hB : B=0
  · have hG : G=0 := by
      by_contra hh
      obtain ⟨a,d,hf,_⟩ := sextic_obstruction (B:=(B:K)) (Or.inr (Rat.cast_ne_zero.mpr hh))
        (Int.cast_ne_zero.mpr hN) hg hc hW
      exact hf (by rw [hB,Rat.cast_zero])
    left
    constructor
    · rw [hB,mul_zero,zero_mul] at hk
      have h := (mul_eq_zero.mp hk.symm).resolve_right (pow_ne_zero _ he)
      rcases mul_eq_zero.mp h with h|h
      · exact Or.inl ((mul_eq_zero.mp h).resolve_left (by norm_num))
      · right
        have hp : 0 < s^2+s+1 := by nlinarith [sq_nonneg (2*s+1)]
        apply sub_eq_zero.mp
        apply mul_left_cancel₀ hp.ne'
        linear_combination h
    · rw [hG,mul_zero] at hg'
      have := (mul_eq_zero.mp hg'.symm).resolve_left (pow_ne_zero _ he)
      linarith
  have hne : 4*s*(s^3-1)*e^2 ≠ 0 := by
    rw [←hk]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hB) (pow_ne_zero _ hD)
  have hs : s≠0 := by intro h;exact hne (by simp [h])
  have hBL : B+L^2 ≠ 0 := by
    intro h
    rw [h,mul_zero] at hb
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero _ he)) hb.symm
  obtain ⟨r,hr⟩ := sextic_phase hN hB hBL hg hc hW
  have hp : s*(s^3-1)=(r*D/(2*e))^2 := by
    rw [div_pow,mul_pow,←hr,hk]
    field_simp
    ring
  have hs' := (quartic_slope hs hp).resolve_left (by intro he';exact hne (by simp [he']))
  refine Or.inr ⟨hs',?_,integral_sextic hB hBL hg hc hW⟩
  have hs0 : s= -1/2 := by linarith
  rw [hs0] at hd' hl hb
  have hD' : D= -1/2 := by linarith
  rw [hD'] at hl hb hg'
  have heq : L=e := by linarith
  rw [heq] at hb
  have hb' : B=3*L^2 := by rw [heq]; linarith
  obtain ⟨a,d,_,h1,h2,h3,h4⟩ := sextic_obstruction (Or.inl (Rat.cast_ne_zero.mpr hB))
    (Int.cast_ne_zero.mpr hN) hg hc hW
  have h5 : G=0 ∨ G=8*L^3 := by
    have h := last_constant h3 h2 h1 h4 (by exact_mod_cast hb')
    exact_mod_cast h
  rw [heq] at h5
  rcases h5 with h5|h5
  · left
    rw [h5,mul_zero] at hg'
    have := (mul_eq_zero.mp hg'.symm).resolve_left (pow_ne_zero _ he)
    linarith
  · right
    rw [h5] at hg'
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    linear_combination -hg'/4

theorem fixed_cofactor {x d w h : F} {s e j : ℚ} {N : ℤ}
    (hN : N ≠ 0) (he : e ≠ 0)
    (hd : d ≠ 0) (hx : x=h-(s:F)*d) (hdef : h^3-N=(e:F)*d)
    (hrow : 4*x^3+d^3+3*d*(w^2-4*(j:F))=4*N)
    (hu : h*algebraMap K[X] F v=algebraMap K[X] F u)
    (hc : IsCoprime u v) (hg : 0 < max u.natDegree v.natDegree) :
    ((s=0 ∨ s=1) ∧ 3*j=e) ∨ (2*s= -1 ∧ (3*j=e ∨ 3*j= -2*e) ∧ ∃ b : ℤ, N=2*b^3) := by
  let D := (4*s^3-1)/3
  have hD : D ≠ 0 := div_ne_zero (sub_ne_zero.mpr (four_slope s)) (by norm_num)
  have hd' : 3*D=4*s^3-1 := mul_div_cancel₀ _ (by norm_num)
  obtain ⟨L,B,G,c,hl,hb,hg',hcc,hc0,hk⟩ := coefficients hD hd' he j
  have hq : (h^3+(L:F)*h-N)^2+(B:F)*h^2+G=(c:F)*w^2 :=
    row_sextic hd (Rat.cast_ne_zero.mpr hD) (by exact_mod_cast hd') (by exact_mod_cast hl)
      (by exact_mod_cast hb) (by exact_mod_cast hg') (by exact_mod_cast hcc) hx hdef hrow
  obtain ⟨W,hW⟩ := rational_sextic hc0 hu hq
  exact tail_phase hN he hD hd' hl hb hg' hk hc hg hW

/-- A fixed nonzero cofactor cannot generate exact triples in a
nonconstant rational family at any nonzero level. -/
theorem exact_fixed {x y z : F} {s e : ℚ} {N : ℤ}
    (hN : N ≠ 0) (he : e ≠ 0) (hd : y+z≠0)
    (hco : (x+(s:F)*(y+z))^3-N=(e:F)*(y+z))
    (hlevel : x^3+y^3+z^3=N)
    (hu : (x+(s:F)*(y+z))*algebraMap K[X] F v=algebraMap K[X] F u)
    (hc : IsCoprime u v) (hg : 0 < max u.natDegree v.natDegree) :
    False := by
  have hrow : 4*x^3+(y+z)^3+3*(y+z)*((y-z)^2-4*((0:ℚ):F))=4*N := by
    rw [Rat.cast_zero]
    linear_combination 4*hlevel
  obtain ⟨_,h⟩|⟨_,h,_⟩ :=
    fixed_cofactor hN he hd (eq_sub_of_add_eq rfl) hco hrow hu hc hg
  · exact he (by linarith)
  · rcases h with h|h <;> exact he (by linarith)

#print axioms fixed_cofactor
#print axioms exact_fixed

end ThreeCubesResearch.PellReturn
