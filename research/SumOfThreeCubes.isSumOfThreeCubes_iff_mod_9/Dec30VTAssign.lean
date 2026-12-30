import Dec30VTMarker

/-! Assigning distinct coprime polynomials of degree log₃ p plus a logarithmic overhead. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset
open scoped Classical

set_option maxHeartbeats 2300000

noncomputable section

variable {p q : ℕ} {S : Finset ℕ} {P : ℕ → Poly} {Q : Poly}

def digits (p : ℕ) := Nat.log 3 p+1

def size (p : ℕ) := digits p+digits (digits p)+2

theorem increasing (h : p≤q) : size p≤ size q := by
  have v : digits p≤digits q := Nat.succ_le_succ (Nat.log_mono_right h)
  have w : digits (digits p)≤digits (digits q) := Nat.succ_le_succ (Nat.log_mono_right v)
  unfold size; omega

theorem room (p : ℕ) : 1+p*size p<3^(size p) := by
  have l : 0<digits p := Nat.succ_pos _
  have b : digits (digits p)≤digits p := Nat.log_lt_self _ l.ne'
  have e : p<3^(digits p) := Nat.lt_pow_succ_log_self (by decide) _
  have t : digits p<3^(digits (digits p)) := Nat.lt_pow_succ_log_self (by decide) _
  have q := Nat.mul_lt_mul_of_lt_of_lt e t
  unfold size
  rw [pow_add,pow_add]
  norm_num
  nlinarith

theorem add (h : p∉S) (v : Coding P S) (z : Q.coeff 0≠0) (i : 0<Q.natDegree)
    (r : derivative Q≠0) (t : ∀ j∈S, IsCoprime Q (P j)) :
    Coding (Function.update P p Q) (insert p S) := by
  constructor
  · intro j l
    rcases mem_insert.mp l with rfl|k
    · simpa
    simpa only [Function.update_of_ne (show j≠p by rintro rfl;exact h k)] using v.zero j k
  · intro j l
    rcases mem_insert.mp l with rfl|k
    · simpa
    simpa only [Function.update_of_ne (show j≠p by rintro rfl;exact h k)] using v.pos j k
  · intro j l
    rcases mem_insert.mp l with rfl|k
    · simpa
    simpa only [Function.update_of_ne (show j≠p by rintro rfl;exact h k)] using v.der j k
  intro j l k m u
  rcases mem_insert.mp l with rfl|a
  · rw [Function.update_self,Function.update_of_ne u.symm]
    exact t _ ((mem_insert.mp m).resolve_left u.symm)
  rw [Function.update_of_ne (show j≠p by rintro rfl;exact h a)]
  rcases mem_insert.mp m with rfl|b
  · rw [Function.update_self]
    exact (t _ a).symm
  rw [Function.update_of_ne (show k≠p by rintro rfl;exact h b)]
  exact v.cop _ a _ b u

theorem assign (S : Finset ℕ) : ∃ P : ℕ → Poly, Coding P S ∧ ∀ p∈S, (P p).natDegree≤ size p := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by constructor <;> simp,by simp⟩
  | insert p S u ih =>
    have h : p∉S := fun z => (lt_irrefl p) (u p z)
    obtain ⟨P,v,y⟩ := ih
    have l : S.card≤p := by
      simpa only [card_range] using card_le_card
        (show S⊆range p from fun j r => mem_range.mpr (u j r))
    have w : cost P S≤p*size p := by
      calc
        _ ≤ ∑ _∈S, size p := sum_le_sum (fun j r => (y j r).trans (increasing (u j r).le))
        _ = S.card*size p := by rw [sum_const,smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ l
    obtain ⟨Q,a,b,c,d,e⟩ := marker (d:=size p) (by unfold size;omega) v
      ((Nat.add_le_add_left w 1).trans_lt (room p))
    refine ⟨_,add h v a b d e,?_⟩
    intro j m
    rcases mem_insert.mp m with rfl|q
    · rw [Function.update_self];exact c
    rw [Function.update_of_ne (show j≠p by rintro rfl;exact h q)]
    exact y _ q

#print axioms room
#print axioms assign

end

end ThreeCubesResearch.VT.Log
