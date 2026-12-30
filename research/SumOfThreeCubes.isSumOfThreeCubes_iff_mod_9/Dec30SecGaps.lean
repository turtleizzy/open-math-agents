import Dec30SecLarge
import Dec30SecQuintic

/-! Gaps in the entire rational two-parameter family of rotated quintics. -/
namespace ThreeCubesResearch.SecantMap

open QC.Rotate
set_option maxHeartbeats 700000

def Outside (n x y u : ℤ) : Prop :=
  ¬ ∃ a b : ℚ, a≠0 ∧ den b (n*a^3)≠0 ∧
    (x:ℚ) = left b (n*a^3)/(a*den b (n*a^3)) ∧
    (y:ℚ) = right b (n*a^3)/(a*den b (n*a^3)) ∧
    (u:ℚ) = third b (n*a^3)/(a*den b (n*a^3))

theorem miss_outside {n x y u : ℤ} (h : Miss n x y u) : Outside n x y u := by
  rintro ⟨a,b,ha,hb,hx,hy,hu⟩
  apply h
  refine ⟨-a⁻¹,?_⟩
  rw [hx,hy,hu]
  exact scaled_quintic (n:=n) ha hb

theorem gaps (n : ℤ) (ha : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (m : ℕ) (hm : 0< m) (H : ℤ) :
    ∃ x y u N : ℤ, H< N ∧ 0< N ∧ n≡N [ZMOD (m:ℤ)] ∧
      x^3+y^3+u^3=N ∧ Six (Outside N) x y u := by
  obtain ⟨x,y,u,N,h,h0,hn,he,a,b,c,d,e,f⟩ := large n ha m hm H
  exact ⟨x,y,u,N,h,h0,hn,he,miss_outside a,miss_outside b,miss_outside c,
    miss_outside d,miss_outside e,miss_outside f⟩

#print axioms gaps

end ThreeCubesResearch.SecantMap
