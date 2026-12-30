import Dec30QCRayMenu

/-! The single-prime case admits one global row by choosing a separate branch at each prime. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n C : ℤ}

def Axis (q : ℕ) := ∃ p : ℕ, p.Prime ∧ Over {p} q

theorem splice (U : ℕ → ℕ → Vec)
    (h : ∀ p : ℕ, p.Prime → Row n Set.univ (U p) ∧ Sharp C {p} (U p)) :
    ∃ T, Row n Set.univ T ∧ ∀ q, Axis q → Bounds C q (T q) := by
  classical
  have a (i : Fin 3) := assemble (fun p j => U p (p^j) i)
  choose A hA using a
  let P : ℕ → Vec := fun q i => A i q
  have hit (q : ℕ) (hq : 0 < q) : (q:ℤ) ∣ cube (P q)-n := by
    rw [←Int.modEq_iff_dvd]
    apply merge hq
    intro p m
    have hp := Nat.prime_of_mem_primeFactors m
    have d := (h p hp).1.1 (p^(q.factorization p)) ⟨pow_pos hp.pos _,fun _ _ => trivial⟩
    have t := dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) d
    rw [Nat.cast_pow] at t
    exact (Int.modEq_iff_dvd.mpr t).trans (cube_congr (fun i => (hA i q p m).symm))
  have comp (q r : ℕ) (hr : 0 < r) (d : q ∣ r) (i) :
      P q i ≡ P r i [ZMOD (q:ℤ)] := by
    apply (hA i).compat (S:=Set.univ) _ ⟨hr,fun _ _ => trivial⟩ d
    intro p _ hp j k e
    have t := (h p hp).1.2 _ (p^k) ⟨pow_pos hp.pos _,fun _ _ => trivial⟩ (pow_dvd_pow _ e) i
    rwa [Nat.cast_pow] at t
  let T (q : ℕ) := if g : Axis q then U g.choose q else P (q^2)
  have low (q : ℕ) (hq : 0 < q) (i) : T q i ≡ P q i [ZMOD (q:ℤ)] := by
    unfold T
    split
    · next g =>
      obtain ⟨hp,hsupp⟩ := g.choose_spec
      apply merge hq
      intro p m
      have e : p=g.choose := hsupp.2 p m
      subst p
      have t := (h _ hp).1.2 _ q ⟨hq,fun _ _ => trivial⟩ (Nat.ordProj_dvd q g.choose) i
      have r := (hA i q g.choose m).symm
      rw [Nat.cast_pow] at t
      exact t.symm.trans r
    exact (comp q (q^2) (by positivity) (dvd_pow_self _ (by decide)) i).symm
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro q hq
    unfold T
    split
    · next g => exact (h _ g.choose_spec.1).1.1 q hq
    simpa using hit (q^2) (pow_pos hq.1 _)
  · intro q r hr d i
    exact ((low q (hr.down d).1 i).trans (comp q r hr.1 d i)).trans
      ((low r hr.1 i).symm.of_dvd (by exact_mod_cast d))
  intro q g
  rw [show T q=U g.choose q from dif_pos g]
  exact (h _ g.choose_spec.1).2 q g.choose_spec.2

theorem axis (hn : GoodTarget n) :
    ∃ (C : ℤ) (T : ℕ → Vec), 0 < C ∧ Row n Set.univ T ∧
      ∀ p : ℕ, p.Prime → Sharp C {p} T := by
  obtain ⟨c,A,hc,_,hA,g⟩ := ray_menu hn 1
  let condition (p : ℕ) (T : ℕ → Vec) : Prop :=
    p.Prime → Row n Set.univ T ∧ Sharp c {p} T
  have one (p : ℕ) : ∃ T, condition p T := by
    by_cases hp : p.Prime
    · obtain ⟨T,m,h⟩ := g {p} (by simpa using hp) (by simp)
      exact ⟨T,fun _ => ⟨hA T m,by simpa using h⟩⟩
    exact ⟨0,fun z => (hp z).elim⟩
  choose U h using one
  obtain ⟨T,r,f⟩ := splice U h
  exact ⟨c,T,hc,r,fun p hp q hq => f q ⟨p,hp,hq⟩⟩

#print axioms axis

end Kit

end ThreeCubesResearch.QC
