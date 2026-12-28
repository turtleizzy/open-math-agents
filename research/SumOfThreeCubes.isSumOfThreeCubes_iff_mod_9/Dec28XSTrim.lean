import Dec28XSTransport

/-! Removing a finite prefix and substituting the remaining scalar series. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset
open scoped Classical

variable {S T : Set ℕ} {M N J : ℕ} {u : ℕ → Label} {x : Digits} {a : ℕ → ℤ}

def trim (T : Set ℕ) (N : ℕ) := {j | N≤j ∧ j∈T}

theorem Bounded.trim (b : Bounded T) (N : ℕ) : Bounded (Sparse.trim T N) := by
  obtain ⟨K,hK⟩ := b
  exact ⟨K,fun m => (card_le_card (box_le (fun _ h => h.2) le_rfl le_rfl)).trans (hK m)⟩

theorem label_trim (pa : Palette T u) (co : Cofinal T)
    (all : ∀ i≥N, i∈T → Rich T u (u i)) :
    ∃ A : Finset Label, ∃ c : ℕ → A, Marks (trim T N) c ∧
      ∀ i∈trim T N, (c i:Label)=u i := by
  obtain ⟨I,hI⟩ := pa
  let A := I.filter (Rich T u)
  have mem (i : ℕ) (si : i∈trim T N) : u i∈A :=
    mem_filter.mpr ⟨hI _ si.2,all i si.1 si.2⟩
  obtain ⟨k,hk,sk⟩ := co N
  let c := fun i => if e : i∈trim T N then (⟨u i,mem i e⟩ : A)
    else ⟨u k,mem k ⟨hk,sk⟩⟩
  have val (i : ℕ) (si : i∈trim T N) : (c i:Label)=u i := by simp [c,si]
  refine ⟨A,c,?_,val⟩
  intro a M
  obtain ⟨i,hi,e,l⟩ := (mem_filter.mp a.property).2 (max M N)
  have si : i∈trim T N := ⟨by omega,l.1⟩
  exact ⟨i,by omega,Subtype.ext ((val i si).trans e),si,
    fun j sj ne => (l.shrink (le_max_left _ _)).2 _ sj.2 ne⟩

theorem low_succ (S : Set ℕ) (a : ℕ → ℤ) (J : ℕ) :
    low S a (J+1) = low S a J + 2^J*(if J∈S then a J else 0) := by
  simp only [low,slice,sum_filter,sum_range_succ]
  split <;> simp [mul_comm]

theorem first_empty (h : ∀ j∈S, M≤j) : slice S M=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨l,s⟩ := slice_mem.mp hj
  exact (not_le.mpr l) (h _ s)

theorem update_sum (x : Digits) (S : Set ℕ) (hj : M≤J) :
    before S x J = before S x M+low (omitted S M) (jump S x) J+(regular S M x).val J := by
  induction J,hj using Nat.le_induction with
  | base =>
    have e : slice (omitted S M) M=∅ := first_empty (fun _ h => h.1)
    simp [regular_start,low,e]
  | succ j hj ih =>
    rw [grouped_update x S hj,ih,low_succ,Digits.next]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ → ι} {f : ι → ℤ}

theorem split_low (fc : ∀ i∈trim T N, f (c i)=a i) (hj : N≤J) :
    low T a J=low T a N+(∑ i, f i*(series (trim T N) c i).val J) := by
  induction J,hj using Nat.le_induction with
  | base =>
    have e : slice (trim T N) N=∅ := first_empty (fun _ h => h.1)
    simp [series,e,block]
  | succ j hj ih =>
    rw [low_succ,ih,weighted_next]
    by_cases sj : j∈T
    · have h : j∈trim T N := ⟨hj,sj⟩
      rw [if_pos h,if_pos sj,fc j h]
      ring
    · have h : j∉trim T N := fun e => sj e.2
      rw [if_neg h,if_neg sj]
      ring

theorem substitute (fc : ∀ i∈trim T N, f (c i)=a i)
    (same : ∀ J : ℕ, low (omitted S M) (jump S x) J ≡ low T a J [ZMOD (2:ℤ)^J]) :
    x.point=origin (before S x M+low T a N) f (scalar (trim T N) c)+(regular S M x).point := by
  have eq : x.lim=((before S x M+low T a N:ℤ):ℤ_[2])+
      (∑ i, (f i:ℤ_[2])*(series (trim T N) c i).lim)+(regular S M x).lim := by
    apply PadicInt.ext_of_toZModPow.mp
    intro r
    let j := max r (max M N)
    have hj : r≤j := le_max_left _ _
    have ev : PadicInt.toZModPow r x.lim=before S x j := by
      unfold before
      split
      · exact x.read (by omega)
      · exact x.read hj
    have m : M≤j := (le_max_left _ _).trans (le_max_right _ _)
    have n : N≤j := (le_max_right _ _).trans (le_max_right _ _)
    have e := (((same j).of_dvd (pow_dvd_pow _ hj)).add_left (before S x M)).add_right
      ((regular S M x).val j)
    rw [←update_sum x S m,split_low fc n,←add_assoc] at e
    have ec := (ZMod.intCast_eq_intCast_iff _ _ ((2:ℕ)^r)).mpr (by simpa using e)
    push_cast at ec
    simp only [ev,map_add,map_sum,map_mul,map_intCast,Digits.read _ hj]
    push_cast
    exact ec
  have e := congrArg (fun v : ℤ_[2] => (v:ℚ_[2])) eq
  simp only [Digits.point,origin,scalar]
  simp only [PadicInt.coe_add,PadicInt.coe_sum,PadicInt.coe_mul,PadicInt.coe_intCast] at e
  exact e

#print axioms substitute
end ThreeCubesResearch.XS.Sparse
