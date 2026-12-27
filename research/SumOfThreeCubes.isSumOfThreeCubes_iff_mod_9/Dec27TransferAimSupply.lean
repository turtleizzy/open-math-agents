import Dec27TransferAim

/-! A primitive multiplier prepared before choosing the residual and the direction. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M m k : ℕ} {T b : ℤ}

def Aim (M m k : ℕ) (T : ℤ) (B : Eis) :=
  ∀ A : Eis, Primitive (B*A) → (m:ℤ)∣(B*A).norm → ∀ t : ℤ, IsCoprime (m:ℤ) t →
    ∀ D : Eis, ∃ R : Eis, Exchange M B R ∧ ell (R*A) ≡ t [ZMOD (m:ℤ)^(k+1)] ∧
       T^2*ell (R*A*D)^2≤(B*A).norm*D.norm

theorem aim_supply (r : Range b P M) (g : Good b P m) (ht : 1≤T) (k Q : ℕ) :
    ∃ B : Eis, Good b Q B.norm ∧ Primitive B ∧ Aim M m k T B := by
  have cm : IsCoprime (m:ℤ) 3 := by
    apply (g.coprime r).symm.of_isCoprime_of_dvd_right
    exact_mod_cast dvd_trans (by decide : 3∣(27:ℕ)) r.ram
  have gm : Good b P (↑(m^(k+1)) : ℤ) := by rw [Int.natCast_pow];exact g.pow _
  obtain ⟨V,hv,pv,sw⟩ := switches r gm Q
  have mn : 0<m^(k+1) := by exact_mod_cast gm.pos
  obtain ⟨_,J,_,dv,r'⟩ := enlarge r.ne P (M*m^(k+1)) (Nat.mul_pos r.pos mn)
  let l := (24*(8*T+1)*T).natAbs+1
  have hl : 24*(8*T+1)*T<(l:ℤ) := by unfold l;omega
  obtain ⟨F,hf⟩ := paths r' (show 1≤8*T+1 by omega) (max Q V.norm.natAbs) l
  have cp := hf.good.separate hv.pos.ne' (le_max_right ..)
  refine ⟨V*F 0,by rw [map_mul];exact hv.mul (hf.good.weaken (le_max_left ..)),
    pv.mul (hf.prim 0) cp,?_⟩
  exact fun _ pr d _ ct => aim ht hl hf ((dvd_mul_right ..).trans dv) ((dvd_mul_left ..).trans dv)
    sw cp pr d ct cm

#print axioms aim_supply

end ThreeCubesResearch.ResidualTransfer
