import Dec30HATorusProgression

/-! A quantitative modular alternative at one scale. The progression is chosen to avoid M. -/
namespace ThreeCubesResearch.HA.Torus

open Finset AddChar ZMod
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {B M H L K t m i j N d r a b : ℕ}

variable {S : Finset ℕ} {Z : ℕ → ℤ} {X R s u h : ℕ} {l : ℤ}


def GoodAt (M X R s : ℕ) (S : Finset ℕ) (Z : ℕ → ℤ) :=
  ∃ (u h : ℕ) (l : ℤ), s ≤ u ∧ 24*u ≤ R ∧ X^(R-24*u) ≤ h ∧ h ≤ X^(R-24*u+1) ∧
    M.Coprime h ∧ l≠0 ∧ |l| ≤ (X:ℤ)^(2*u-s) ∧
    ∀ i ∈ S, ∃ z : ℤ, (X:ℤ)^(2*R) ∣ z-l*h*Z i ∧ |z| ≤ (X:ℤ)^(2*R-20*u-s)

def Rel (X R s m : ℕ) (S : Finset ℕ) (Z : ℕ → ℤ) :=
  ∃ (w : ℕ → ℤ) (i : ℕ) (z : ℤ), i ∈ S ∧ w i ≠ 0 ∧
    (∀ j ∈ S, |w j| ≤ (X:ℤ)^(73*s)) ∧
    (X:ℤ)^(2*R) ∣ z-∑ j ∈ S,w j*Z j ∧ |z| ≤ (X:ℤ)^(R+(96*m+48)*s)

theorem slice (M X R s : ℕ) (S : Finset ℕ) (Z : ℕ → ℤ)
    (xp : 2*M+1 ≤ X) (mp : 0 < M) (u : 4*S.card+4 ≤ X) (sp : 0 < s) (r : 24*s ≤ R) :
    GoodAt M X R s S Z ∨ Rel X R s S.card S Z := by
  let B := X^(2*R)
  let K := X^(24*s)
  let L := X^(R-24*s)
  have x : 0 < X := by omega
  have x' : (1:ℤ) ≤ X := by omega
  have bp : 0 < B := Nat.pow_pos x
  let _ : NeZero B := ⟨bp.ne'⟩
  have lp : 0 < L := Nat.pow_pos x
  have kp : 4*Fintype.card S+4 ≤ K := by
    rw [Fintype.card_coe]
    exact u.trans (Nat.le_self_pow (by omega : 24*s ≠ 0) _)
  have p : (K:ℤ)=(X:ℤ)^(24*s) := by simp [K]
  have b : (B:ℤ)=(X:ℤ)^(2*R) := by simp [B]
  have j : (L:ℤ)=(X:ℤ)^(R-24*s) := by simp [L]
  rcases Torus.split (B:=B) (fun i : S => Z i) lp M K kp with
      ⟨w,v,t⟩|⟨a,⟨i,ai⟩,e,y⟩
  · left
    let h := 1+M*(L+w)
    refine ⟨s,h,1,le_rfl,r,?_,?_,(Nat.coprime_add_mul_left_right M 1 _).mpr (by simp),
      by decide,by rw [abs_one];exact one_le_pow₀ x',?_⟩
    · exact (Nat.le_add_right L w).trans
        ((Nat.le_mul_of_pos_left _ mp).trans (Nat.le_add_left ..))
    · rw [pow_succ]
      have a := Nat.mul_le_mul_left M (show L+w ≤ L+L by omega)
      have e := Nat.mul_le_mul_left L xp
      unfold h L at *
      nlinarith only [e,a,lp]
    intro i hi
    have l := t ⟨i,hi⟩
    let z := rem B ((h:ℤ)*Z i)
    refine ⟨z,by rw [one_mul,←b];exact rem_dvd B _,?_⟩
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<K by unfold K;positivity)
    change (K:ℤ)*|z| ≤ _
    exact (show (K:ℤ)*|z| ≤ B from l).trans (by
      rw [p,b,←pow_add]
      exact pow_le_pow_right₀ x' (by omega))
  right
  let w (j : ℕ) : ℤ := if v : j ∈ S then M*a ⟨j,v⟩ else 0
  have sum : ∑ j ∈ S,w j*Z j = (M:ℤ)*∑ i : S,a i*Z i := by
    rw [←sum_attach S, mul_sum]
    change ∑ i : S,w i*Z i = _
    exact sum_congr rfl fun i _ => by simp [w,i.property,mul_assoc]
  let z := rem B ((M:ℤ)*∑ i : S,a i*Z i)
  refine ⟨w,i,z,i.property,?_,?_,?_,?_⟩
  · simpa [w,i.property] using mul_ne_zero (show (M:ℤ)≠0 by positivity) ai
  · intro i hi
    have t := e ⟨i,hi⟩
    change |if _ : i ∈ S then _ else _| ≤ _
    rw [dif_pos hi,abs_mul,abs_of_pos (by positivity : (0:ℤ)<M)]
    apply (mul_le_mul (by omega : (M:ℤ)≤X) t (by positivity) (by positivity)).trans
    rw [p,←pow_mul,←pow_succ']
    exact pow_le_pow_right₀ x' (by omega)
  · rw [←b,sum];exact rem_dvd B _
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<L by exact_mod_cast lp)
  rw [Fintype.card_coe] at y
  apply y.trans
  rw [j,p,b,←pow_mul,←pow_add,←pow_add]
  exact pow_le_pow_right₀ x' (by
    rw [show 24*s*(4*S.card+1)=96*S.card*s+24*s by ring,add_mul];omega)

#print axioms slice

end
end ThreeCubesResearch.HA.Torus
