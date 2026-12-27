import Dec27MarkedRows

/-! A singular lifting lemma that works at a composite modulus. -/
namespace ThreeCubesResearch.MarkedShift

def Taylor (f : ℤ → ℤ) (a : ℤ) : Prop :=
  ∀ m x y : ℤ, m∣x → m∣y → ∃ v : ℤ, f (x+y) = f x + y*(a+m*v)

variable {f : ℤ → ℤ} {m M a b c d g l w h : ℤ}

private theorem quartic (hf : ∀ x, f x=f 0+a*x+b*x^2+c*x^3+d*x^4) : Taylor f a := by
  rintro m _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  refine ⟨b*(2*x+y)+m*c*(3*x^2+3*x*y+y^2)+m^2*d*(4*x^3+6*x^2*y+4*x*y^2+y^3),?_⟩
  linear_combination hf (m*x+m*y) - hf (m*x)

theorem taylor (g b l d : ℤ) : Taylor (J12 g b l d) (Der g b l d) := by
  apply quartic (b:=-54*g*b*(l-3*b*d)+3*P g b d*(18*b^2-3*P g b d))
    (c:=54*g^2*(l-3*b*d)-162*g*b*P g b d) (d:=162*g^2*P g b d)
  intro x
  unfold J12 R C T Der P
  ring

theorem Taylor.lift (hf : Taylor f a) (ha : w*a ≡ h [ZMOD h*M])
    (hs : 12*h^2*M∣f 0) (k : ℕ) :
    ∃ u : ℤ, 12*h*M ∣ u ∧ 12*h^2*M^(k+1) ∣ f u := by
  induction k with
  | zero => exact ⟨0,dvd_zero _,by simpa using hs⟩
  | succ k ih =>
    obtain ⟨x,hx,t,ht⟩ := ih
    let y := -(12*h*M^(k+1)*t*w)
    have hy : 12*h*M ∣ y := ⟨-(M^k*t*w),by unfold y;ring⟩
    have dv : h*M ∣ 12*h*M := ⟨12,by ring⟩
    obtain ⟨v,hv⟩ := hf (h*M) x y (dvd_trans dv hx) (dvd_trans dv hy)
    obtain ⟨j,hj⟩ := ha.dvd
    refine ⟨x+y,dvd_add hx hy,t*(j-w*v),?_⟩
    rw [hv,ht]
    unfold y
    linear_combination 12*h*M^(k+1)*t*hj

theorem Taylor.reduce (hf : Taylor f a) (hM : 0 < M) (ha : w*a ≡ h [ZMOD h*M])
    (hs : 12*h^2*M∣f 0) (k : ℕ) :
    ∃ u : ℤ, M^k ≤ u ∧ u < 13*M^k ∧ 12*M^k ∣ f u := by
  obtain ⟨x,_,hx⟩ := hf.lift ha hs k
  have hd : 12*M^k∣ f x := dvd_trans (show 12*M^k ∣ 12*h^2*M^(k+1) from
    ⟨h^2*M,by ring⟩) hx
  let q := 12*M^k
  let y := (x-M^k)%q+M^k
  have hq : 0 < q := by unfold q;positivity
  have hy : q∣y-x := by
    refine ⟨-((x-M^k)/q),?_⟩
    unfold y
    rw [Int.emod_def]
    ring
  have hlo := Int.emod_nonneg (x-M^k) hq.ne'
  have hhi := Int.emod_lt_of_pos (x-M^k) hq
  obtain ⟨v,hv⟩ := hf 1 x (y-x) (one_dvd _) (one_dvd _)
  rw [show x+(y-x)=y by ring] at hv
  refine ⟨y,by unfold y;omega,by unfold y;unfold q at hhi ⊢;omega,?_⟩
  rw [hv]
  exact dvd_add hd (dvd_mul_of_dvd_left hy _)

#print axioms taylor
#print axioms Taylor.reduce
end ThreeCubesResearch.MarkedShift
