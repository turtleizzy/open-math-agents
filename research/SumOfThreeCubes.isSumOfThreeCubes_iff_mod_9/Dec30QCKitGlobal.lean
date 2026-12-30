import Dec30QCKitRow
import Dec30QCKitChoose
import Dec30QCKitCover

/-! A chosen partial row extends without altering its supported representatives. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n : ℤ} {S : Set ℕ} {T : ℕ → Vec}

theorem prime_row (hn : GoodTarget n) {p : ℕ} (hp : p.Prime) :
    ∃ S : Set ℕ, ∃ T, p ∈ S ∧ Row n S T := by
  obtain ⟨b,_⟩ := get_base 2 1
  obtain ⟨d,u⟩ := b.tests.cover {p} (by simpa using hp) (by simp)
  obtain ⟨a,_,cp⟩ := choose_branch hn (b.rad d) p hp.pos
  obtain ⟨_,V,_,e,_⟩ := a.row (b.no_cube d)
  exact ⟨a.safe,V,⟨u (show p ∈ (↑({p} : Finset ℕ) : Set ℕ) by simp),cp⟩,e⟩

theorem cube_congr {x y : Vec} {m : ℤ} (e : ∀ i, x i ≡ y i [ZMOD m]) :
    cube x ≡ cube y [ZMOD m] :=
  (((e 0).pow 3).add ((e 1).pow 3)).add ((e 2).pow 3)

theorem Row.complete_aux (h : Row n S T) (hn : GoodTarget n) :
    ∃ P : ℕ → Vec, (∀ q : ℕ, 0 < q → (q:ℤ) ∣ cube (P q)-n) ∧
      (∀ q r : ℕ, 0 < r → q ∣ r → ∀ i, P q i ≡ P r i [ZMOD (q:ℤ)]) ∧
      ∀ q, Over S q → ∀ i, P q i ≡ T q i [ZMOD (q:ℤ)] := by
  let localData (p : ℕ) (U : ℕ → Vec) : Prop := p.Prime →
      (∃ Z : Set ℕ, p ∈ Z ∧ Row n Z U) ∧ (p ∈ S → U=T)
  have pick (p : ℕ) : ∃ U, localData p U := by
    by_cases m : p ∈ S
    · exact ⟨T,fun _ => ⟨⟨S,m,h⟩,fun _ => rfl⟩⟩
    by_cases hp : p.Prime
    · obtain ⟨Z,U,e,t⟩ := prime_row hn hp
      exact ⟨U,fun _ => ⟨⟨Z,e,t⟩,fun f => (m f).elim⟩⟩
    exact ⟨0,fun g => (hp g).elim⟩
  choose U hU using pick
  have a (i : Fin 3) := assemble (fun p j => U p (p^j) i)
  choose A hA using a
  let P : ℕ → Vec := fun q i => A i q
  refine ⟨P,?_,?_,?_⟩
  · intro q hq
    rw [←Int.modEq_iff_dvd]
    apply merge hq
    intro p m
    have hp := Nat.prime_of_mem_primeFactors m
    obtain ⟨Z,z,r⟩ := (hU p hp).1
    have d := r.1 _ (over_prime hp z (q.factorization p))
    have t := dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) d
    rw [Nat.cast_pow] at t
    exact (Int.modEq_iff_dvd.mpr t).trans (cube_congr (fun i => (hA i q p m).symm))
  · intro q r hr d i
    apply (hA i).compat (S:=Set.univ) _ ⟨hr,fun _ _ => trivial⟩ d
    intro p _ hp j k e
    obtain ⟨Z,m,u⟩ := (hU p hp).1
    have t := u.2 _ _ (over_prime hp m k) (pow_dvd_pow _ e) i
    rwa [Nat.cast_pow] at t
  intro q hq i
  apply merge hq.1
  intro p m
  have hp := Nat.prime_of_mem_primeFactors m
  have t := h.2 _ _ hq (Nat.ordProj_dvd q p) i
  change T (p^(q.factorization p)) i ≡ T q i [ZMOD ((p^(q.factorization p):ℕ):ℤ)] at t
  rw [Nat.cast_pow] at t
  have l := hA i q p m
  dsimp only at l
  rw [(hU p hp).2 (hq.2 p m)] at l
  exact l.trans t

theorem Row.complete (h : Row n S T) (hn : GoodTarget n) :
    ∃ U : ℕ → Vec, Row n Set.univ U ∧ ∀ q, Over S q → U q=T q := by
  classical
  obtain ⟨P,hP,compat,e⟩ := h.complete_aux hn
  let U (q : ℕ) := if Over S q then T q else P (q^2)
  have g (q : ℕ) (hq : 0 < q) (i) : U q i ≡ P q i [ZMOD (q:ℤ)] := by
    unfold U
    split
    · next s => exact (e q s i).symm
    exact (compat q (q^2) (by positivity) (dvd_pow_self _ (by decide)) i).symm
  refine ⟨U,⟨?_,?_⟩,fun q m => if_pos m⟩
  · intro q hq
    have t := hP (q^2) (pow_pos hq.1 _)
    rw [Nat.cast_pow] at t
    unfold U
    split
    · next m => exact h.1 q m
    exact t
  intro q r hr d i
  exact ((g q (hr.down d).1 i).trans (compat q r hr.1 d i)).trans
    ((g r hr.1 i).symm.of_dvd (by exact_mod_cast d))

#print axioms Row.complete

end Kit

end ThreeCubesResearch.QC
