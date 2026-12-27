import Dec27IDShiftBasis

/-! Real units in the cubic order, including a nonintegral trace gap. -/
namespace ThreeCubesResearch.IDShift
open NormGrid
noncomputable section

def E (x : ℝ) (A : Vec ℤ) := (A.r:ℝ)+A.s*x+A.t*x^2
def Q (x : ℝ) (A : Vec ℤ) :=
  (A.r:ℝ)^2+(A.s*x)^2+(A.t*x^2)^2-A.r*(A.s*x)-A.r*(A.t*x^2)-(A.s*x)*(A.t*x^2)

variable {n : ℤ} {x : ℝ} {U : Vec ℤ}

theorem E_mul (hx : x^3=n) (A B : Vec ℤ) :
    E x (mul n A B) = E x A * E x B := by
  simp only [E,mul]; push_cast;rw [←hx];ring

theorem E_adj (hx : x^3=n) (A : Vec ℤ) : E x (adj n A) = Q x A := by
  simp only [E,adj,Q];push_cast;rw [←hx];ring

theorem E_factor (hx : x^3=n) (A : Vec ℤ) : ((N n A:ℤ):ℝ) = E x A * Q x A := by
  have h := ReciprocalPlane.real_factor x A.r A.s A.t
  rw [hx] at h
  unfold N
  push_cast
  exact h

theorem Q_bound (x : ℝ) (A : Vec ℤ) : (3*A.t*x^2-E x A)^2≤4*Q x A := by
  unfold E Q
  nlinarith [sq_nonneg ((A.r:ℝ)-A.s*x)]

theorem Q_nonneg (x : ℝ) (A : Vec ℤ) : 0≤Q x A := by
  nlinarith [Q_bound x A,sq_nonneg (3*A.t*x^2-E x A)]

theorem E_zero (hn : ReciprocalPlane.Noncube n) (hx : x^3=n) (A : Vec ℤ) (ha : E x A=0) :
    A.s=0 ∧ A.t=0 := by
  by_contra! h
  have hnz : N n A≠0 := ReciprocalPlane.norm_ne hn (or_iff_not_imp_left.mpr (fun hs => h (not_ne_iff.mp hs)))
  have eq : ((N n A:ℤ):ℝ)=0 := by rw [E_factor hx,ha,zero_mul]
  exact hnz (by exact_mod_cast eq)

theorem real_unit (hn : ReciprocalPlane.Noncube n) (hx : x^3=n) :
    ∃ U, N n U=1 ∧ 1<E x U := by
  obtain ⟨U,hu,hj,-⟩ := basis hn
  have he : 1=E x U * Q x U := by simpa [hu] using E_factor hx U
  rcases lt_trichotomy (E x U) 1 with e|e|e
  · refine ⟨_,adj_unit hu,?_⟩
    rw [E_adj hx]
    have hp : 0<Q x U := lt_of_le_of_ne (Q_nonneg _ _) (by intro h;rw [←h,mul_zero] at he;norm_num at he)
    nlinarith [mul_lt_mul_of_pos_right e hp]
  · obtain ⟨hb,hc⟩ := E_zero hn hx ⟨U.r-1,U.s,U.t⟩ (by unfold E at e ⊢;push_cast;linarith)
    change U.s=0 at hb
    change U.t=0 at hc
    exact False.elim (hj (by simp [jump,hb,hc]))
  exact ⟨U,hu,e⟩

theorem unit_gap (hn : ReciprocalPlane.Noncube n) (hx : x^3=n) (hu : N n U=1)
    (he : 1<E x U) {a : ℤ} (ha : a≠0) (z : ℤ) : (a:ℝ)*(E x U-1)^2/(2*E x U)≠z := by
  intro h
  rw [div_eq_iff (by linarith : 2*E x U≠0)] at h
  let W := mul n U U
  let T : Vec ℤ := ⟨a*(W.r-2*U.r+1)-2*z*U.r,a*(W.s-2*U.s)-2*z*U.s,a*(W.t-2*U.t)-2*z*U.t⟩
  have eq : E x T=0 := by
    have hw : E x W=E x U*E x U := E_mul hx U U
    dsimp only [T,E] at *
    push_cast
    linear_combination h+(a:ℝ)*hw
  obtain ⟨hs,ht⟩ := E_zero hn hx T eq
  simp only [T,W,mul] at hs ht
  have ht0 : U.t=0 := hn.homogeneous (y:=U.s) (by
    apply mul_left_cancel₀ ha
    linear_combination U.t*hs-U.s*ht)
  have hs0 : U.s=0 := by
    have h3 : U.s^3=0 := by
      apply mul_left_cancel₀ ha
      rw [ht0] at ht
      linear_combination U.s*ht
    exact Classical.byContradiction fun he' => pow_ne_zero 3 he' h3
  have hr : U.r=1 := (Odd.pow_inj (by decide : Odd 3)).mp (by simpa [N,hs0,ht0] using hu)
  simp [E,hs0,ht0,hr] at he

def power (n : ℤ) (U : Vec ℤ) : ℕ → Vec ℤ
  | 0 => base 1
  | k+1 => mul n U (power n U k)

theorem power_unit (hu : N n U=1) (k : ℕ) : N n (power n U k)=1 := by
  induction k with
  | zero => simp [power,base,N]
  | succ k ih => rw [power,NormGrid.norm_mul,ih,hu,mul_one]

theorem E_power (hx : x^3=n) (U : Vec ℤ) (k : ℕ) : E x (power n U k)=E x U^k := by
  induction k with
  | zero => simp [power,base,E]
  | succ k ih => rw [power,E_mul hx,ih,pow_succ']

#print axioms real_unit
#print axioms unit_gap
#print axioms power_unit
#print axioms E_power

end
end ThreeCubesResearch.IDShift
