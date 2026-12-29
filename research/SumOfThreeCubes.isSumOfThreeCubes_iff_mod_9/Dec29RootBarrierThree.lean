import Dec29RootBarrierOutput

/-! For every admissible size choice one of three ranges furnishes a useful line vector. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven Block

def range (E B H K g S : ℕ) : Prop :=
  (g=1+E*B ∧ S=1) ∨ (g=1 ∧ S=K) ∨ (K≤ g ∧ g≤(2*E+1)*K ∧ S=H)

variable {n D : ℤ} {A : Vec} {T : ℕ → Vec} {E B H K L : ℕ}

theorem three (s : Scales D A E B H K L) (f : Fixed n D A E T) :
    ∃ g S, range E B H K g S ∧ test D A E T B g S := by
  let u := (1+E*B)*B
  have pe := f.pos
  have pk := s.kp
  have ph := s.hp
  have pb := s.bp
  have hu : 0< u := by unfold u; positivity
  have du : B∣u := dvd_mul_left _ _
  by_cases z : polar (A-D • T u) A=0
  · obtain ⟨t,m,j,c⟩ := packet s (T u)
    rcases split_step (by positivity : (0:ℤ)< B) (by positivity : (0:ℤ)< K)
      (by positivity : (0:ℤ)< E) H (t*(T u 0)^2) with ⟨G,k,o,w,v,y⟩|⟨r,k,o,w,v,y⟩
    · refine ⟨1,K,Or.inr (Or.inl ⟨rfl,rfl⟩),output s f hu du z c v o ?_ (by simp) ⟨0,by simp⟩ pk ?_
        (y.trans (by omega))⟩
      · apply w.trans
        have b : (H:ℤ)≤ K := by exact_mod_cast s.le
        exact mul_le_mul (by omega) b (by positivity) (by positivity)
      · rw [s.cast,show (2*(E:ℤ)+1)*(H*K*L)=(K:ℤ)*((2*E+1)*H)*L by ring]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right (by omega)
          (by positivity))) (by positivity)
    · have rpos : 0≤ r := by omega
      let g := 1+E*r.toNat
      have ge : (g:ℤ)=1+(E:ℤ)*r := by unfold g;push_cast;rw [Int.toNat_of_nonneg rpos]
      have gr : K≤ g := by
        have e : 1≤(E:ℤ) := by omega
        have q := mul_le_mul_of_nonneg_right e rpos
        omega
      have hi : 1+(E:ℤ)*r≤(2*(E:ℤ)+1)*K := by
        linarith [mul_le_mul_of_nonneg_left w (by positivity : (0:ℤ)≤ E),
          show (1:ℤ)≤ K by omega]
      have up : g≤(2*E+1)*K := by exact_mod_cast (ge.trans_le hi)
      refine ⟨g,H,Or.inr (Or.inr ⟨gr,up,rfl⟩),output s f hu du z c v (by positivity) hi
        (dvd_of_eq ge) ⟨r.toNat,rfl⟩ ph ?_ y⟩
      rw [s.cast,show (2*(E:ℤ)+1)*(H*K*L)=(H:ℤ)*((2*E+1)*K)*L by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
  · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,front s f z⟩

#print axioms three

end ThreeCubesResearch.RootBarrier
