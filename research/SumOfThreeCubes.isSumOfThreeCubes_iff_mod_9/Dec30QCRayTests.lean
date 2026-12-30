import Dec30QCRayRow

/-! Each prime now consumes at most one ternary label, including the exceptional denominator primes. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n : ℤ} {k : ℕ}

namespace Base

variable (b : Base k)

def omitProd := 3 * ∏ i, b.a i

theorem primitive_set (hn : GoodTarget n) :
    ∃ F : ∀ d : Ray k, Branch n (b.rad d),
      (∀ d, (F d).primitive ∧ b.omitProd.Coprime (F d).delta.natAbs) ∧
      Pairwise (fun i j => (F i).delta.natAbs.Coprime (F j).delta.natAbs) := by
  let P (d : Ray k) (v : ℕ) : Prop :=
    ∃ z : Branch n (b.rad d), z.primitive ∧ b.omitProd.Coprime z.delta.natAbs ∧ v=z.delta.natAbs
  have choose (d : Ray k) (M : ℕ) (hm : 0 < M) :
      ∃ v, 0 < v ∧ M.Coprime v ∧ P d v := by
    have p : 0 < b.omitProd := mul_pos (by decide)
      (Finset.prod_pos fun i _ => (b.pp i).pos)
    have ne : b.rad d ≠ 0 := fun e => b.no_cube d ⟨0,by rw [e];norm_num⟩
    obtain ⟨z,hz,nz,h⟩ := primitive_branch hn ne (mul_pos hm p)
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] at h
    exact ⟨z.delta.natAbs,Int.natAbs_pos.mpr nz,h.of_dvd_left (dvd_mul_right _ _),
      z,hz,h.of_dvd_left (dvd_mul_left _ _),rfl⟩
  obtain ⟨v,h,cp⟩ := pack P choose
  unfold P at h
  choose F e using h
  refine ⟨F,fun i => ⟨(e i).1,(e i).2.1⟩,fun i j ne => ?_⟩
  dsimp only
  rw [←(e i).2.2,←(e j).2.2]
  exact cp ne

theorem place_tests (F : ∀ d : Ray k, Branch n (b.rad d))
    (h : ∀ d, (F d).primitive ∧ b.omitProd.Coprime (F d).delta.natAbs)
    (cp : Pairwise (fun i j => (F i).delta.natAbs.Coprime (F j).delta.natAbs)) :
    Tests (fun d => (F d).places) := by
  intro p hp
  obtain ⟨f,hf⟩ := b.tests p hp
  by_cases sp : p%3=1
  · exact ⟨f,fun x y e d eq => (h d).1.split hp sp (hf x y e d eq)⟩
  by_cases a : ∃ d : Ray k, p ∣ (F d).delta.natAbs
  · obtain ⟨d,m⟩ := a
    have t := hp.coprime_iff_not_dvd.mp ((h d).2.symm.of_dvd_left m)
    have u : p≠3 := by
      intro e
      exact t (e ▸ dvd_mul_right _ _)
    have v : ∀ i, p ≠ b.a i := by
      intro i e
      exact t (dvd_mul_of_dvd_right (e.symm ▸ Finset.dvd_prod_of_mem b.a (Finset.mem_univ i)) _)
    have hn : ¬3∣p := fun e => u ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp e).symm
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    have inert : p%3=2 := by omega
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (ray_nz d)
    change d.val i ≠ 0 at hi
    refine ⟨fun x => x i,fun x y e l eq => ?_⟩
    change x i=y i at e
    have ne : d ≠ l := by
      intro z
      apply hi
      rw [z,eq,Pi.sub_apply,e,sub_self]
    have g := hp.coprime_iff_not_dvd.mp ((cp ne).of_dvd_left m)
    exact Branch.safe_place hp ⟨at_inert hp inert (b.away hp v _),(prime_cop hp).mpr g⟩
  push Not at a
  exact ⟨f,fun x y e d eq => Branch.safe_place hp
    ⟨hf x y e d eq,(prime_cop hp).mpr (a d)⟩⟩

#print axioms primitive_set
#print axioms place_tests
end Base

end Kit

end ThreeCubesResearch.QC
