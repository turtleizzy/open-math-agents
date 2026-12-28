import Dec28XSAnnuli
import Dec28XSBranch
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
A criterion using only three ordinary integers in each finite test.
They may change with the cutoff. Each interval [N,2N] carries its own
count of failures, with a common bound K.
-/
namespace ThreeCubesResearch.XS.Sparse

open Filter Finset Branch

def sample (a : ℤ) : Short where
  val j := center a (2^j)
  bound j := by
    have p := pow_pos (by decide : (0:ℤ)<2) j
    have e := (center_spec a p).1
    omega
  stable j := by
    have e (i : ℕ) := (center_spec a (pow_pos (by decide : (0:ℤ)<2) i)).2
    exact ((e j).trans ((e (j+1)).symm.of_dvd (pow_dvd_pow _ (Nat.le_succ _)))).dvd

theorem sample_congr {a b : ℤ} {j L : ℕ} (h : a ≡ b [ZMOD (2:ℤ)^L]) (hj : j≤L) :
    (sample a).val j=(sample b).val j := by
  have e := h.of_dvd (pow_dvd_pow _ hj)
  unfold Int.ModEq at e
  simp [sample,center,e]

theorem sample_final (a : ℤ) : ∃ M : ℕ, ∀ j≥M, (sample a).val j=a := by
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (2*|a|) (by decide : (1:ℤ)<2)
  refine ⟨M,?_⟩
  intro j hj
  have e := center_spec a (pow_pos (by decide : (0:ℤ)<2) j)
  have small := hM.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hj)
  exact (sub_eq_zero.mp (Exchange.divisibility e.2.dvd
    ((abs_sub _ _).trans_lt (by have := e.1; omega)))).symm

def failures (n : ℤ) (r : ℕ → ℕ) (x y z : Short) (N : ℕ) :=
  ((Icc N (2*N)).filter (fun j => ¬(2:ℤ)^(j+r j) ∣
    x.val j^3+y.val j^3+z.val j^3-n)).card

def test (n : ℤ) (r : ℕ → ℕ) (K L : ℕ) : Prop :=
  ∃ a b c : ℤ, |a|<2^(2*L) ∧ |b|<2^(2*L) ∧ |c|<2^(2*L) ∧
    ∀ N≤L, failures n r (sample a) (sample b) (sample c) N≤K

theorem identical {n : ℤ} {r : ℕ → ℕ} {x y z u v w : Short} {N : ℕ}
    (h : ∀ j∈Icc N (2*N), x.val j=u.val j ∧ y.val j=v.val j ∧ z.val j=w.val j) :
    failures n r x y z N=failures n r u v w N := by
  unfold failures
  apply congrArg Finset.card
  apply filter_congr
  intro j hj
  obtain ⟨a,b,c⟩ := h j hj
  rw [a,b,c]

theorem tests_of_exact {n : ℤ} (h : Represented n) (r : ℕ → ℕ) :
    ∃ K : ℕ, ∀ L, test n r K L := by
  obtain ⟨a,b,c,e⟩ := h
  obtain ⟨A,hA⟩ := sample_final a
  obtain ⟨B,hB⟩ := sample_final b
  obtain ⟨C,hC⟩ := sample_final c
  let K := max A (max B C)
  refine ⟨K,?_⟩
  intro L
  refine ⟨(sample a).val (2*L),(sample b).val (2*L),(sample c).val (2*L),
    (sample a).bound _,(sample b).bound _,(sample c).bound _,?_⟩
  intro N hn
  have same (u : ℤ) (j : ℕ) (hj : j∈Icc N (2*N)) :
      (sample ((sample u).val (2*L))).val j=(sample u).val j := by
    apply sample_congr (L:=2*L)
    · exact (center_spec _ (pow_pos (by decide : (0:ℤ)<2) _)).2
    · have h := mem_Icc.mp hj
      omega
  rw [identical (u:=sample a) (v:=sample b) (w:=sample c)
    (fun j hj => ⟨same a j hj,same b j hj,same c j hj⟩)]
  rw [←card_range K]
  apply card_le_card
  intro j hj
  obtain ⟨_,ne⟩ := mem_filter.mp hj
  rw [mem_range]
  by_contra! h
  apply ne
  rw [hA _ ((le_max_left _ _).trans h),hB _ (by dsimp [K] at h; omega),
    hC _ (by dsimp [K] at h; omega),e,sub_self]
  exact dvd_zero _

local notation "𝓤" => Ultrafilter.toFilter (hyperfilter ℕ)

theorem compact_short (x : ℕ → Short) :
    ∃ u : Short, ∀ j, ∀ᶠ L : ℕ in 𝓤, u.val j=(x L).val j := by
  have one (j : ℕ) : ∃ a : ℤ, ∀ᶠ L : ℕ in 𝓤, a=(x L).val j := by
    let I := Icc (-(2:ℤ)^j) (2^j)
    have e : ∀ᶠ L : ℕ in 𝓤, ∃ a∈(I:Set ℤ), a=(x L).val j :=
      Eventually.of_forall (fun L => ⟨_,mem_Icc.mpr (abs_le.mp ((x L).bound j).le),rfl⟩)
    obtain ⟨a,_,ha⟩ := (Ultrafilter.eventually_exists_mem_iff I.finite_toSet).mp e
    exact ⟨a,ha⟩
  choose v hv using one
  refine ⟨⟨v,?_,?_⟩,hv⟩
  · intro j
    obtain ⟨L,e⟩ := (hv j).exists
    rw [e]
    exact (x L).bound j
  · intro j
    obtain ⟨L,e1,e2⟩ := ((hv (j+1)).and (hv j)).exists
    rw [e1,e2]
    exact (x L).stable j

theorem common {n : ℤ} {r : ℕ → ℕ} {K : ℕ} (t : ∀ L, test n r K L) :
    ∃ x y z : Short, ∀ N, failures n r x y z N≤K := by
  unfold test at t
  choose a b c h using t
  obtain ⟨x,hx⟩ := compact_short (fun L => sample (a L))
  obtain ⟨y,hy⟩ := compact_short (fun L => sample (b L))
  obtain ⟨z,hz⟩ := compact_short (fun L => sample (c L))
  refine ⟨x,y,z,?_⟩
  intro N
  have f : ∀ᶠ L : ℕ in 𝓤, ∀ j∈Icc N (2*N),
      x.val j=(sample (a L)).val j ∧ y.val j=(sample (b L)).val j ∧
      z.val j=(sample (c L)).val j := by
    rw [Finset.eventually_all]
    exact fun j _ => (hx j).and ((hy j).and (hz j))
  obtain ⟨L,e,le⟩ := (f.and ((eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop)).exists
  rw [identical e]
  exact (h L).2.2.2 N le

theorem exact_iff_tests (n : ℤ) {r : ℕ → ℕ}
    (grow : ∀ m : ℕ, ∃ M : ℕ, ∀ j≥M, m≤r j) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔ ∃ K : ℕ, ∀ L, test n r K L := by
  constructor
  · rintro ⟨a,b,c,e⟩
    exact tests_of_exact ⟨a,b,c,e.symm⟩ r
  · rintro ⟨K,hK⟩
    obtain ⟨x,y,z,h⟩ := common hK
    apply (exact_iff_annuli n).mpr
    let S := {j : ℕ | ¬(2:ℤ)^(j+r j) ∣ x.val j^3+y.val j^3+z.val j^3-n}
    refine ⟨x,y,z,?_⟩
    intro m
    obtain ⟨M,hM⟩ := grow m
    refine ⟨S,M,⟨K,fun N => ?_⟩,?_⟩
    · simpa only [box,S,Set.mem_ofPred_eq,failures] using h N
    · intro j hj sj
      exact (pow_dvd_pow (2:ℤ) (Nat.add_le_add_left (hM j hj) j)).trans (not_not.mp sj)

theorem exact_iff_log_tests (n : ℤ) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔ ∃ K : ℕ, ∀ L, test n (Nat.log 2) K L := by
  apply exact_iff_tests
  intro m
  exact ⟨2^m,fun j hj => (Nat.le_log_iff_pow_le (by decide) ((lt_of_lt_of_le (by positivity : 0<(2:ℕ)^m) hj).ne')).mpr hj⟩

#print axioms exact_iff_tests
#print axioms exact_iff_log_tests
end ThreeCubesResearch.XS.Sparse
