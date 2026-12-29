import Dec29FXCriticalPairs

/-! Integral exchange on a family of cubic surfaces, as used for
the small-coordinate estimate in Dec29FXReciprocal.md. -/

namespace ThreeCubesResearch.FX.Rec

structure Coef (R : Type*) where
  r : R
  c : R

structure Point (R : Type*) where
  x : R
  y : R
  l : R

namespace Coef

variable {R : Type*} [CommRing R] {b : Coef R} {P : Point R}

def next (b : Coef R) : Coef R := ⟨-b.r*b.c,(-b.r*b.c)*b.c⟩
def On (b : Coef R) (P : Point R) : Prop :=
  b.r*P.x^3+P.y^3-b.c=P.l*P.x*P.y

def step (b : Coef R) (P : Point R) : Point R :=
  let z := P.l*P.y-b.r*P.x^2
  ⟨P.y,z,P.l*z-b.r*P.x*P.y^2⟩

theorem exchange (e : b.On P) : P.x*(b.step P).y=P.y^3-b.c := by
  unfold On at e
  simp only [step]
  linear_combination -e

theorem recover_x (e : b.On P) :
    (b.step P).l*P.y=(b.step P).y^2+b.next.r*P.x := by
  unfold On at e
  simp only [step,next]
  linear_combination -b.r*P.x*e

theorem recover_l (e : b.On P) :
    (b.step P).l*P.x=P.y^2*(b.step P).y-P.l*b.c := by
  unfold On at e
  simp only [step]
  linear_combination -P.l*e

theorem step_on (e : b.On P) : b.next.On (b.step P) := by
  unfold On at *
  simp only [step,next]
  linear_combination b.r*(P.x*(P.l*P.y-b.r*P.x^2)-b.c)*e

end Coef

variable {n : ℤ} {b : Coef ℤ} {P : Point ℤ}

def param (n : ℤ) : ℕ → Coef ℤ
  | 0 => ⟨1,n⟩
  | k+1 => (param n k).next

def orbit (n : ℤ) (P : Point ℤ) : ℕ → Point ℤ
  | 0 => P
  | k+1 => (param n k).step (orbit n P k)

theorem orbit_on (h : (param n 0).On P) (k : ℕ) :
    (param n k).On (orbit n P k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Coef.step_on ih

theorem param_growth (hn : 1 < |n|) (k : ℕ) :
    (1≤|(param n k).r| ∧ (k:ℤ)+2 ≤ |(param n k).c|) ∧
    |(param n k).c| < |(param n (k+1)).c| := by
  have h (a : Coef ℤ) (p : 1 ≤ |a.r|) (q : 2 ≤ |a.c|) :
      1 ≤ |a.next.r| ∧ |a.c| < |a.next.c| := by
    simp only [Coef.next,abs_mul,abs_neg]
    have t : |a.c| ≤ |a.r| * |a.c| := by nlinarith
    exact ⟨by omega,by nlinarith⟩
  induction k with
  | zero =>
    have a : 1 ≤ |(param n 0).r| := by simp [param]
    have b : 2 ≤ |(param n 0).c| := by simp [param];omega
    exact ⟨⟨a,by simpa using b⟩,(h _ a b).2⟩
  | succ k ih =>
    have a : 1≤|(param n (k+1)).r| := (h _ ih.1.1 (by omega)).1
    have b : ((k+1:ℕ):ℤ)+2 ≤ |(param n (k+1)).c| := by omega
    exact ⟨⟨a,b⟩,(h _ a (by omega)).2⟩

theorem param_mono (hn : 1 < |n|) {j k : ℕ} (jk : j ≤ k) :
    |(param n j).c| ≤ |(param n k).c| :=
  (strictMono_nat_of_lt_succ (fun i => (param_growth hn i).2)).monotone jk

structure Primitive (b : Coef ℤ) (P : Point ℤ) : Prop where
  on : b.On P
  x : IsCoprime b.c P.x
  y : IsCoprime b.c P.y

theorem Primitive.nz (h : Primitive b P) (hb : 1 < |b.c|) :
    P.x ≠ 0 ∧ P.y ≠ 0 := by
  have a (t : ℤ) (c : IsCoprime b.c t) : t ≠ 0 := by
    intro e
    have f := Int.isUnit_iff_abs_eq.mp (c.isUnit_of_dvd (by rw [e]; exact dvd_zero _))
    omega
  exact ⟨a _ h.x,a _ h.y⟩

theorem reverse_step (hb : 1 < |b.next.c|) (h : Primitive b.next P) :
    ∃ Q, Primitive b Q ∧ b.step Q=P := by
  obtain ⟨y,z,l⟩ := P
  have e : b.next.r*y^3+z^3-b.next.c=l*y*z := h.on
  have cy : IsCoprime b.c y := h.x.of_mul_left_right
  have rz : IsCoprime b.next.r z := h.y.of_mul_left_left
  have yn : y ≠ 0 := (h.nz hb).1
  have zn : z ≠ 0 := (h.nz hb).2
  have yz : IsCoprime y z := by
    obtain ⟨m,u,g⟩ := h.x
    change m*b.next.c+u*y=1 at g
    exact ⟨u+m*(b.next.r*y^2-l*z),m*z^2,by linear_combination m*e+g⟩
  have rn : b.next.c=b.next.r*b.c := rfl
  have az : z ∣ b.next.r*(y^3-b.c) := by
    exact ⟨l*y-z^2,by rw [rn] at e; linear_combination e⟩
  obtain ⟨x,hx⟩ := rz.symm.dvd_of_dvd_mul_left az
  have cx : IsCoprime b.c x := by
    have p : IsCoprime b.c (y^3) := cy.pow_right
    obtain ⟨m,u,g⟩ := p
    exact ⟨m+u,u*z,by linear_combination g-u*hx⟩
  have ay : y ∣ z^2*(b.r*x^2+z) := by
    refine ⟨b.r*y^2*(y^3-2*b.c)+l*z-b.next.r*y^2,?_⟩
    simp only [Coef.next] at e ⊢
    linear_combination e-b.r*(y^3-b.c+z*x)*hx
  obtain ⟨w,hw⟩ := yz.pow_right.dvd_of_dvd_mul_left ay
  have on : b.On ⟨x,y,w⟩ := by
    simp only [Coef.On]
    linear_combination hx+x*hw
  have hy : (b.step ⟨x,y,w⟩).y=z := by simp only [Coef.step];linear_combination -hw
  have hh : (b.step ⟨x,y,w⟩).l=l := by
    have k := Coef.step_on on
    unfold Coef.On at k
    rw [hy] at k
    change b.next.r*y^3+z^3-b.next.c=(b.step ⟨x,y,w⟩).l*y*z at k
    apply mul_right_cancel₀ zn
    apply mul_right_cancel₀ yn
    linear_combination e-k
  exact ⟨⟨x,y,w⟩,⟨on,cx,cy⟩,by cases hh; simp [Coef.step] at hy ⊢; exact hy⟩

#print axioms Coef.exchange
#print axioms Coef.recover_x
#print axioms Coef.recover_l
#print axioms Coef.step_on
#print axioms param_growth
#print axioms reverse_step

end ThreeCubesResearch.FX.Rec
