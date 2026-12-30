import Dec30QCDrawTilt

/-! A representative with a finite unconditional coordinate range and a sharper bound on separated inputs. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

variable {q : ℕ} {c m a b D H : ℤ} {x y : Vec}

theorem truncate (hq : 0 < q) (s : (q:ℤ)^2 ∣ cube x-m) :
    ∃ v : Vec, (∀ i, v i ≡ x i [ZMOD (q:ℤ)]) ∧
      (q:ℤ)^2 ∣ cube v-m ∧ sz v ≤ sz x ∧ sz v ≤ (q:ℤ)^2 := by
  by_cases z : sz x ≤ (q:ℤ)^2
  · exact ⟨x,fun _ => Int.ModEq.rfl,s,le_rfl,z⟩
  let v : Vec := fun i => x i % (q:ℤ)^2
  have e (i) : v i ≡ x i [ZMOD (q:ℤ)^2] := by simp [v,Int.ModEq]
  have p : 0 < (q:ℤ)^2 := by positivity
  have b : sz v ≤ (q:ℤ)^2 := by
    apply bound
    intro i
    unfold v
    rw [abs_of_nonneg (Int.emod_nonneg _ p.ne')]
    exact (Int.emod_lt_of_pos _ p).le
  have u : cube v ≡ cube x [ZMOD (q:ℤ)^2] :=
    (((e 0).pow 3).add ((e 1).pow 3)).add ((e 2).pow 3)
  refine ⟨v,fun i => (e i).of_dvd (dvd_pow_self _ (by decide)),?_,b.trans (not_le.mp z).le,b⟩
  exact ((Int.modEq_iff_dvd.mpr s).trans u.symm).dvd

theorem compressed (z : c ≠ 0) (hq : 0 < q) (h : 0 < H) (d : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (enough : 16*(q:ℤ) ≤ H*D)
    (e : Aligned q c a b x) (hit : (q:ℤ)^2 ∣ cube x-m) :
    ∃ v : Vec, (∀ i, v i ≡ x i [ZMOD (q:ℤ)]) ∧
      (q:ℤ)^2 ∣ cube v-m ∧ sz v ≤ (q:ℤ)^2 ∧
      (Wide q a b D → sz v ≤ 3*q*(c^2*H)) := by
  by_cases w : Wide q a b D
  · obtain ⟨T,f,g,t⟩ := e.short z hq h d small enough w hit
    obtain ⟨v,u,j,k,l⟩ := truncate hq g
    exact ⟨v,fun i => (u i).trans (f i),j,l,fun _ => k.trans t⟩
  obtain ⟨v,u,j,_,l⟩ := truncate hq hit
  exact ⟨v,u,j,l,fun k => (w k).elim⟩

#print axioms compressed

end Draw

end ThreeCubesResearch.QC
