import TangentLifts

/-! Exact integral tangent vectors with prescribed prime-power reductions. -/
namespace ThreeCubesResearch.TangentDirectionCRT
open CubicPath TangentPencil TangentLifts

theorem glue {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ i, m i≠0)
    (cop : Pairwise (fun i j => (m i).Coprime (m j))) (n : ℤ) (P : Point ℤ)
    (hP : PrimitiveNumerators P) (V : (i : ι) → Point (ZMod (m i)))
    (hV : ∀ i, mix (n:ZMod (m i)) (reduce (m i) P) (V i)=0) (h0 : ∀ i, V i 3=0) :
    ∃ U : Point ℤ, mix n P U=0 ∧ U 3=0 ∧ ∀ i, reduce (m i) U=V i := by
  classical
  obtain ⟨S,hs3,hs⟩ := normal_section n P hP
  have pp : Set.Pairwise (Finset.univ : Finset ι) (fun i j => (m i).Coprime (m j)) :=
    fun _ _ _ _ h => cop h
  let raw (j : Fin 4) := (Nat.chineseRemainderOfFinset (fun i => (V i j).val) m Finset.univ
    (fun i _ => hm i) pp).val
  let T : Point ℤ := fun j => if j=3 then 0 else raw j
  have red (i : ι) : reduce (m i) T=V i := by
    let : NeZero (m i) := ⟨hm i⟩
    funext j
    by_cases h : j=3
    · subst j; simp [T,reduce,h0]
    · have z := (Nat.chineseRemainderOfFinset (fun i => (V i j).val) m Finset.univ
        (fun i _ => hm i) pp).property i (Finset.mem_univ i)
      have e := (ZMod.natCast_eq_natCast_iff _ _ (m i)).2 z
      simpa [T,reduce,raw,h] using e
  refine ⟨retract n P S T,retract_mem hs T,by simp [retract,lin,T,hs3],?_⟩
  intro i
  exact (reduce_retract (m i) n P S T ((red i).symm ▸ hV i)).trans (red i)

theorem two {a b : ℕ} (ha : a≠0) (hb : b≠0) (hab : a.Coprime b) (n : ℤ) (P : Point ℤ)
    (hP : PrimitiveNumerators P) (U : Point (ZMod a)) (V : Point (ZMod b))
    (hu : mix (n:ZMod a) (reduce a P) U=0) (hv : mix (n:ZMod b) (reduce b P) V=0)
    (hu0 : U 3=0) (hv0 : V 3=0) : ∃ W : Point ℤ, mix n P W=0 ∧ W 3=0 ∧
      reduce a W=U ∧ reduce b W=V := by
  let m : Bool → ℕ := fun t => if t then b else a
  let w : (t : Bool) → Point (ZMod (m t)) := fun t => match t with | false => U | true => V
  have cop : Pairwise (fun i j => (m i).Coprime (m j)) := by
    intro i j e; cases i <;> cases j <;> first | contradiction | exact hab | exact hab.symm
  obtain ⟨W,ht,h0,hr⟩ := glue m (by intro i; cases i <;> first | exact ha | exact hb) cop n P hP w
    (by intro i; cases i <;> first | exact hu | exact hv)
    (by intro i; cases i <;> first | exact hu0 | exact hv0)
  exact ⟨W,ht,h0,hr false,hr true⟩

#print axioms glue
#print axioms two
end ThreeCubesResearch.TangentDirectionCRT
