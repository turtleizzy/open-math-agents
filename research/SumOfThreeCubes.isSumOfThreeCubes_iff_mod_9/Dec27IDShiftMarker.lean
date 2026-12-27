import Dec27IDShiftRotate

/-! In a progression of four powers, the four Pell markers cannot all vanish. -/
namespace ThreeCubesResearch.IDShift
open NormGrid
noncomputable section
variable {n x : ℤ} {θ : ℝ} {A U : Vec ℤ}

theorem product_assoc (n : ℤ) (P Q R : Vec ℤ) :
    mul n (mul n P Q) R=mul n P (mul n Q R) := by
  apply Vec.ext <;> simp only [mul] <;> ring

theorem power_add (n : ℤ) (U : Vec ℤ) (j k : ℕ) :
    power n U (j+k) = mul n (power n U j) (power n U k) := by
  induction j with
  | zero => simp [power,base,mul]
  | succ j ih => rw [Nat.succ_add,power,power,ih,product_assoc]

theorem rot_add (n : ℤ) (A U : Vec ℤ) (k j : ℕ) :
    rotate n A U (k+j) = mul n (rotate n A U k) (power n U j) := by
  rw [rotate,rotate,power_add,product_assoc]

theorem adj_product (n : ℤ) (P Q : Vec ℤ) :
    adj n (mul n P Q)=mul n (adj n P) (adj n Q) := by
  apply Vec.ext <;> simp only [mul,adj] <;> ring

theorem delta_ne (hn : ReciprocalPlane.Noncube n)
    (hu : N n U=1) (he : E θ U≠1) : delta n U≠0 := by
  have h : U.s≠0 ∨ U.t≠0 := by
    by_contra! h
    have hr : U.r=1 := (Odd.pow_inj (by decide : Odd 3)).mp (by simpa [N,h.1,h.2] using hu)
    exact he (by simp [E,hr,h.1,h.2])
  intro e
  apply ReciprocalPlane.norm_ne hn (r:=U.r-1) h
  unfold delta adj at e
  unfold ReciprocalPlane.norm
  unfold N at hu
  linear_combination hu-e

theorem cayley (hu : N n U=1) (P : Vec ℤ) :
    (mul n (mul n (mul n P U) U) U).s-3*U.r*(mul n (mul n P U) U).s+
      3*(adj n U).r*(mul n P U).s-P.s=0 := by
  unfold N at hu
  simp only [mul,adj]
  linear_combination P.s*hu

def rotMarker (n x : ℤ) (A U : Vec ℤ) (k : ℕ) :=
  x^2-n*(adj n (rotate n A U k)).s

theorem marker_eq (n x : ℤ) (A U : Vec ℤ) (k : ℕ) :
    rotMarker n x A U k = marker n (rotate n A U k).r (rotate n A U k).s
      (rotate n A U k).t x := by
  simp only [rotMarker,marker,adj]
  ring

theorem marker_block (hn : ReciprocalPlane.Noncube n) (hx : θ^3=n) (hu : N n U=1)
    (he : 1<E θ U) (hx0 : x≠0) (A : Vec ℤ) (k : ℕ) {j : ℕ} (hj : 0<j) :
    ∃ i : ℕ, i<4 ∧ rotMarker n x A U (k+j*i)≠0 := by
  let V := adj n (power n U j)
  have hv := power_unit hu j
  have hV : N n V=1 := adj_unit hv
  have hVe : E θ V≠1 := by
    intro e
    have h : 1=E θ (power n U j)*E θ V := by
      simpa only [V,E_adj hx,hv,Int.cast_one] using E_factor hx (power n U j)
    rw [e,mul_one,E_power hx] at h
    exact (one_lt_pow₀ he hj.ne').ne h
  have hd := delta_ne hn hV hVe
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.mul_succ,Nat.mul_zero,add_zero,←add_assoc,rotMarker] at h0 h1 h2 h3
  let P := adj n (rotate n A U k)
  rw [rot_add,adj_product] at h1
  rw [rot_add,rot_add,adj_product,adj_product] at h2
  rw [rot_add,rot_add,rot_add,adj_product,adj_product,adj_product] at h3
  change x^2-n*P.s=0 at h0
  change x^2-n*(mul n P V).s=0 at h1
  change x^2-n*(mul n (mul n P V) V).s=0 at h2
  change x^2-n*(mul n (mul n (mul n P V) V) V).s=0 at h3
  apply mul_ne_zero hd (pow_ne_zero 2 hx0)
  unfold delta
  linear_combination h3-3*V.r*h2+3*(adj n V).r*h1-h0+n*cayley hV P

#print axioms marker_block
end
end ThreeCubesResearch.IDShift
