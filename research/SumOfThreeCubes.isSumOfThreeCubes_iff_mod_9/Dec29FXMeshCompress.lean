import Dec29FXMeshCompare

/-! The large cluster at a late scale can be tested at each earlier scale
on its own set of primes. Its rational coordinates have bounded height. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS

variable {T : ℕ → Vec} {S U : Finset ℕ} {n C : ℤ} {M J t : ℕ} {X : QVec}

def Extraction (T : ℕ → Vec) (S : Finset ℕ) (t : ℕ) : Prop :=
  ∀ U ⊆ S, 200 ≤ U.card →
    ∃ (V : Finset ℕ) (Y : QVec), V ⊆ U ∧ U.card ≤ 9 * (V.card + 40) ∧
      Low Y t ∧ Fits T Y V t

theorem PrimeSet.subset (p : PrimeSet S n M) (sub : U ⊆ S) :
    PrimeSet U n M := fun a ha => p a (sub ha)

theorem finite_low (J : ℕ) : {X | Low X J}.Finite := by
  let h : ℤ := (J:ℤ)^2574
  let f : Vec × ℤ → QVec := fun z => ratio z.1 z.2
  have finite := ((Set.finite_Icc (fun _ : Fin 3 => -h) (fun _ => h)).prod
    (Set.finite_Icc (-h) h)).image f
  apply finite.subset
  intro X hx
  obtain ⟨d,A,_,sd,sa,hX⟩ := hx
  exact ⟨(A,d),⟨⟨fun i => (abs_le.mp (sa i)).1, fun i => (abs_le.mp (sa i)).2⟩,
    abs_le.mp sd⟩,hX.symm⟩

theorem pigeonhole {α : Type*} {F : Set α} (fin : F.Finite) (P : α → ℕ → Prop)
    (all : ∀ m, ∃ k : ℕ, m ≤ k ∧ ∃ x ∈ F, P x k) :
    ∃ x ∈ F, ∀ m, ∃ k : ℕ, m ≤ k ∧ P x k := by
  classical
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨_,_,x,hx,_⟩ := all 0
    exact (Set.notMem_empty x hx).elim
  | @insert a F _ _ ih =>
    by_cases persist : ∀ m, ∃ k : ℕ, m ≤ k ∧ P a k
    · exact ⟨a,Set.mem_insert _ _,persist⟩
    push Not at persist
    obtain ⟨bound,stop⟩ := persist
    have old (m : ℕ) : ∃ k : ℕ, m ≤ k ∧ ∃ x ∈ F, P x k := by
      obtain ⟨k,lk,x,hx,good⟩ := all (max bound m)
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · exact (stop k (le_trans (le_max_left ..) lk) good).elim
      · exact ⟨k,le_trans (le_max_right ..) lk,x,h,good⟩
    obtain ⟨x,hx,prop⟩ := ih old
    exact ⟨x, Set.mem_insert_of_mem _ hx, prop⟩

theorem compress (f : Family n C T) (ps : PrimeSet S n M) (start : 2 ≤ J)
    (run : ∀ s, J ≤ s → Extraction T S s)
    (sub : U ⊆ S) (big : 4405 ≤ U.card) (late : J ≤ t)
    (low : Low X t) (fitX : Fits T X U t) :
    Low X J := by
  classical
  let good := fun j : ℕ => J ≤ j ∧ j ≤ t ∧ Low X j
  have any : ∃ j, good j := ⟨t,late,le_rfl,low⟩
  let j := Nat.find any
  obtain ⟨lo,hi,l⟩ : good j := Nat.find_spec any
  by_cases eq : j = J
  · exact eq ▸ l
  have h : J ≤ j-1 := by omega
  obtain ⟨V,Y,vu,m,y,matchY⟩ := run (j-1) h U sub (by omega)
  have len : 450 ≤ V.card := by omega
  have old : Low X (j-1+1) := by rw [show j-1+1 = j by omega]; exact l
  have xy := compare f (ps.subset (vu.trans sub)) len (start.trans h)
    (show j-1 ≤ t by omega) old y (fun p hp => fitX p (vu hp)) matchY
  have smaller : good (j-1) := ⟨h,by omega,xy.symm ▸ y⟩
  have bad : j ≤ j-1 := Nat.find_min' any smaller
  omega

theorem extraction_recovery (f : Family n (factor n M) T)
    (ps : PrimeSet S n M) (big : 40000 ≤ S.card)
    (start : 2 ≤ J) (run : ∀ s, J ≤ s → Extraction T S s) :
    Represented n := by
  classical
  have fin := (finite_low J).prod S.powerset.finite_toSet
  let P := fun z : QVec × Finset ℕ => fun t : ℕ =>
    4405 ≤ z.2.card ∧ Fits T z.1 z.2 t
  have supply (m : ℕ) : ∃ t : ℕ, m ≤ t ∧
      ∃ z ∈ {X | Low X J} ×ˢ (S.powerset : Set (Finset ℕ)), P z t := by
    let t := max J m
    have late : J ≤ t := le_max_left ..
    obtain ⟨U,X,sub,len,b,matchX⟩ := run t late S (Finset.Subset.refl _) (by omega)
    have count : 4405 ≤ U.card := by omega
    exact ⟨t,le_max_right ..,(X,U),⟨compress f ps start run sub count late b matchX,
      Finset.mem_powerset.mpr sub⟩,count,matchX⟩
  obtain ⟨⟨Y,V⟩,⟨lo,mem⟩,unbounded⟩ := pigeonhole fin P supply
  obtain ⟨d,A,nd,_,_,r⟩ : Low Y J := lo
  have sub : V ⊆ S := Finset.mem_powerset.mp mem
  obtain ⟨_,_,cnt,_⟩ := unbounded 1
  change 4405 ≤ V.card at cnt
  apply square_recovery (D := d) (A := A) f (ps.subset sub) (by omega) nd
  intro p hp k i
  obtain ⟨t,large,_,near⟩ := unbounded (p^k)
  have u : Approx T Y p t := near p hp
  rw [r] at u
  have t1 := (pow_pos (ps p (sub hp)).1.pos k).trans_le large
  exact u.down f (ps p (sub hp)).1 nd
    (large.trans (le_self_pow₀ t1 (by decide : (18:ℕ) ≠ 0)))

#print axioms finite_low
#print axioms pigeonhole
#print axioms compress
#print axioms extraction_recovery

end ThreeCubesResearch.MeshSharp
