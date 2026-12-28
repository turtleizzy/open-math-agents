import Dec28OrientHit

/-! An integer statement with both coordinates prescribed. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {b n Y d T H : ℤ} {P M m j k : ℕ}

def FullPairs (M m k : ℕ) (d T H : ℤ) :=
  ∀ a c : ℤ, IsCoprime (m:ℤ) (a+c) →
    a^2-a*c+c^2 ≡ H [ZMOD (m:ℤ)^(k+1)] →
    ∀ u v : ℤ, ∃ X Z : ℤ, X^2-X*Z+Z^2=H ∧ IsCoprime X Z ∧
      X+Z ≡ d [ZMOD M] ∧ X ≡ a [ZMOD (m:ℤ)^(k+1)] ∧ Z ≡ c [ZMOD (m:ℤ)^(k+1)] ∧
      3*T^2*(u*X+v*Z)^2 ≤ H*(u^2+u*v+v^2)

theorem Fan.pairs {N : ℕ} (h : Fan b P N m k Y d T H)
    (dv : (m:ℤ)∣H) (ht : IsCoprime (m:ℤ) 3) (md : M∣N) :
    FullPairs M m k d T H := by
  intro a c cp e u v
  have t : (⟨a,c⟩ : Eis).norm ≡ H [ZMOD (m:ℤ)^(k+1)] := by rw [norm_formula];exact e
  obtain ⟨C,hc,nc,dc,r⟩ := h.hit (D:=⟨a,c⟩) dv ht cp t ⟨2*u+v,u-v⟩
  exact ⟨C.re,C.im,by rw [←norm_formula];exact nc,hc.primitive.coords,
    hc.mark.of_dvd (by exact_mod_cast md),dc.1,dc.2,axis_bound u v r⟩

def FixedPart (m : ℕ) (J H : ℤ) : Prop :=
  0<J ∧ (m:ℤ)∣J ∧ ∃ w : ℤ, H=J*w ∧ IsCoprime (m:ℤ) w

theorem ExactPart.fixed (h : ExactPart M j H) (hj : 0<j) (dv : m∣j) :
    FixedPart m ((j:ℤ)^cycleBound M) H := by
  obtain ⟨w,e,c⟩ := h
  have q : (m:ℤ)∣j := by exact_mod_cast dv
  exact ⟨by positivity,q.trans (dvd_pow_self _ (cycleBound_pos M).ne'),w,e,
    c.of_isCoprime_of_dvd_left q⟩

theorem FixedPart.dvd {J : ℤ} (h : FixedPart m J H) : (m:ℤ)∣H := by
  obtain ⟨_,dv,w,rfl,_⟩ := h
  exact dvd_mul_of_dvd_left dv w

#print axioms Fan.pairs

end ThreeCubesResearch.ResidualTransfer
