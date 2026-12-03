import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic

/-! Residue-field certificates for the fixed second denominator 11.
The final test covers every level residue using nonzero cube scalings. -/
namespace ThreeCubesResearch.RadialUniversalSummand11

structure Row where
  level : ℕ
  s : ℕ
  z : ℕ
  w : ℕ
  t : ℕ

def valid (p : ℕ) (r : Row) : Bool :=
  r.s%p != 0 && r.w%p != 0 && (r.w+r.t)%p != 0 &&
  (r.t%p != 0 || r.z%p != 0) &&
  (3*r.s*r.w^2+r.s^3+4*r.z^3)%p == 4*r.level%p &&
  (3*r.s*r.t^2+11^6*(r.s^3+4*r.z^3))%p == 4*r.level%p

def scaled (p n : ℕ) (r : Row) : Bool :=
  (List.range (p-1)).any fun a => r.level*(a+1)^3%p == n

def covered (p : ℕ) (rows : List Row) : Bool :=
  rows.all (valid p) && (List.range p).all fun n => rows.any (scaled p n)

def rows : ℕ → List Row
  | 7 => [⟨0, 1, 0, 3, 3⟩, ⟨1, 1, 0, 1, 1⟩, ⟨2, 1, 1, 1, 1⟩, ⟨3, 3, 1, 1, 1⟩]
  | 13 => [⟨0, 1, 0, 2, 3⟩, ⟨1, 1, 1, 2, 4⟩, ⟨2, 1, 1, 1, 0⟩, ⟨4, 1, 2, 4, 5⟩]
  | 17 => [⟨0, 1, 1, 2, 7⟩, ⟨1, 1, 2, 8, 2⟩]
  | 19 => [⟨0, 1, 0, 5, 5⟩, ⟨1, 1, 0, 1, 1⟩, ⟨2, 1, 1, 1, 1⟩, ⟨4, 1, 0, 9, 9⟩]
  | 23 => [⟨0, 1, 1, 11, 10⟩, ⟨1, 1, 0, 1, 11⟩]
  | 29 => [⟨0, 1, 5, 6, 11⟩, ⟨1, 1, 4, 14, 9⟩]
  | 31 => [⟨0, 1, 0, 14, 3⟩, ⟨1, 1, 1, 14, 6⟩, ⟨3, 1, 6, 6, 15⟩, ⟨5, 1, 4, 13, 6⟩]
  | 37 => [⟨0, 1, 0, 7, 7⟩, ⟨1, 1, 0, 1, 1⟩, ⟨2, 1, 0, 8, 8⟩, ⟨3, 1, 0, 4, 4⟩]
  | 41 => [⟨0, 1, 3, 14, 20⟩, ⟨1, 1, 0, 1, 2⟩]
  | 43 => [⟨0, 1, 0, 10, 20⟩, ⟨1, 1, 1, 10, 3⟩, ⟨3, 1, 5, 3, 14⟩, ⟨7, 1, 3, 4, 6⟩]
  | 47 => [⟨0, 1, 1, 22, 1⟩, ⟨1, 1, 0, 1, 6⟩]
  | 53 => [⟨0, 1, 1, 4, 24⟩, ⟨1, 1, 0, 1, 22⟩]
  | 59 => [⟨0, 1, 2, 15, 23⟩, ⟨1, 1, 0, 1, 22⟩]
  | 61 => [⟨0, 1, 0, 9, 23⟩, ⟨1, 1, 0, 1, 12⟩, ⟨2, 1, 1, 1, 17⟩, ⟨4, 1, 6, 12, 3⟩]
  | 67 => [⟨0, 1, 0, 25, 24⟩, ⟨1, 1, 0, 1, 32⟩, ⟨2, 1, 0, 28, 20⟩, ⟨4, 1, 1, 19, 7⟩]
  | 71 => [⟨0, 1, 2, 29, 25⟩, ⟨1, 1, 11, 5, 5⟩]
  | 73 => [⟨0, 1, 0, 30, 1⟩, ⟨1, 1, 1, 30, 36⟩, ⟨2, 1, 1, 1, 18⟩, ⟨4, 1, 12, 16, 18⟩]
  | 79 => [⟨0, 1, 0, 37, 30⟩, ⟨1, 1, 1, 37, 29⟩, ⟨2, 1, 1, 1, 37⟩, ⟨4, 1, 0, 20, 22⟩]
  | 83 => [⟨0, 1, 1, 21, 20⟩, ⟨1, 1, 0, 1, 21⟩]
  | 89 => [⟨0, 1, 2, 16, 25⟩, ⟨1, 1, 0, 1, 21⟩]
  | 97 => [⟨0, 1, 0, 41, 40⟩, ⟨1, 1, 6, 2, 19⟩, ⟨2, 1, 1, 1, 9⟩, ⟨4, 1, 3, 39, 8⟩]
  | 101 => [⟨0, 1, 3, 43, 34⟩, ⟨1, 1, 2, 23, 39⟩]
  | 103 => [⟨0, 1, 0, 31, 42⟩, ⟨1, 1, 0, 1, 17⟩, ⟨2, 1, 5, 30, 24⟩, ⟨4, 1, 1, 48, 6⟩]
  | 107 => [⟨0, 1, 1, 26, 45⟩, ⟨1, 1, 0, 1, 11⟩]
  | 109 => [⟨0, 1, 0, 6, 29⟩, ⟨1, 1, 0, 1, 32⟩, ⟨3, 1, 2, 50, 17⟩, ⟨9, 1, 1, 44, 27⟩]
  | 113 => [⟨0, 1, 1, 6, 37⟩, ⟨1, 1, 2, 49, 31⟩]
  | 127 => [⟨0, 1, 0, 13, 31⟩, ⟨1, 1, 0, 1, 44⟩, ⟨3, 1, 2, 45, 27⟩, ⟨9, 1, 3, 48, 42⟩]
  | 131 => [⟨0, 1, 4, 58, 39⟩, ⟨1, 1, 2, 54, 33⟩]
  | 137 => [⟨0, 1, 1, 27, 43⟩, ⟨1, 1, 0, 1, 15⟩]
  | 139 => [⟨0, 1, 0, 18, 50⟩, ⟨1, 1, 2, 19, 58⟩, ⟨2, 1, 2, 49, 20⟩, ⟨3, 1, 4, 17, 18⟩]
  | 149 => [⟨0, 1, 3, 19, 41⟩, ⟨1, 1, 5, 35, 28⟩]
  | 151 => [⟨0, 1, 0, 72, 53⟩, ⟨1, 1, 0, 1, 58⟩, ⟨2, 1, 0, 42, 12⟩, ⟨4, 1, 4, 11, 36⟩]
  | 157 => [⟨0, 1, 0, 44, 3⟩, ⟨1, 1, 0, 1, 30⟩, ⟨3, 1, 0, 29, 22⟩, ⟨9, 1, 1, 30, 34⟩]
  | 163 => [⟨0, 1, 0, 39, 75⟩, ⟨1, 1, 1, 39, 6⟩, ⟨2, 1, 0, 33, 38⟩, ⟨3, 1, 0, 59, 24⟩]
  | 167 => [⟨0, 1, 1, 80, 66⟩, ⟨1, 1, 5, 70, 70⟩]
  | 173 => [⟨0, 1, 1, 70, 77⟩, ⟨1, 1, 4, 66, 45⟩]
  | 179 => [⟨0, 1, 2, 40, 77⟩, ⟨1, 1, 3, 12, 49⟩]
  | 181 => [⟨0, 1, 0, 28, 18⟩, ⟨1, 1, 2, 78, 42⟩, ⟨2, 1, 6, 4, 42⟩, ⟨3, 1, 0, 8, 50⟩]
  | 191 => [⟨0, 1, 2, 84, 69⟩, ⟨1, 1, 2, 93, 54⟩]
  | 193 => [⟨0, 1, 0, 8, 33⟩, ⟨1, 1, 11, 51, 62⟩, ⟨2, 1, 0, 18, 34⟩, ⟨4, 1, 4, 62, 93⟩]
  | 197 => [⟨0, 1, 1, 8, 10⟩, ⟨1, 1, 4, 21, 26⟩]
  | 199 => [⟨0, 1, 0, 71, 24⟩, ⟨1, 1, 1, 71, 32⟩, ⟨2, 1, 2, 43, 42⟩, ⟨4, 1, 0, 76, 52⟩]
  | _ => []

def primes : List ℕ := [7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

theorem small_primes : ∀ p : Fin 201, 7 ≤ p.val → p.val ≠ 11 → p.val.Prime → p.val ∈ primes := by decide +kernel

private theorem check_7 : covered 7 (rows 7) = true := by decide +kernel
private theorem check_13 : covered 13 (rows 13) = true := by decide +kernel
private theorem check_17 : covered 17 (rows 17) = true := by decide +kernel
private theorem check_19 : covered 19 (rows 19) = true := by decide +kernel
private theorem check_23 : covered 23 (rows 23) = true := by decide +kernel
private theorem check_29 : covered 29 (rows 29) = true := by decide +kernel
private theorem check_31 : covered 31 (rows 31) = true := by decide +kernel
private theorem check_37 : covered 37 (rows 37) = true := by decide +kernel
private theorem check_41 : covered 41 (rows 41) = true := by decide +kernel
private theorem check_43 : covered 43 (rows 43) = true := by decide +kernel
private theorem check_47 : covered 47 (rows 47) = true := by decide +kernel
private theorem check_53 : covered 53 (rows 53) = true := by decide +kernel
private theorem check_59 : covered 59 (rows 59) = true := by decide +kernel
private theorem check_61 : covered 61 (rows 61) = true := by decide +kernel
private theorem check_67 : covered 67 (rows 67) = true := by decide +kernel
private theorem check_71 : covered 71 (rows 71) = true := by decide +kernel
private theorem check_73 : covered 73 (rows 73) = true := by decide +kernel
private theorem check_79 : covered 79 (rows 79) = true := by decide +kernel
private theorem check_83 : covered 83 (rows 83) = true := by decide +kernel
private theorem check_89 : covered 89 (rows 89) = true := by decide +kernel
private theorem check_97 : covered 97 (rows 97) = true := by decide +kernel
private theorem check_101 : covered 101 (rows 101) = true := by decide +kernel
private theorem check_103 : covered 103 (rows 103) = true := by decide +kernel
private theorem check_107 : covered 107 (rows 107) = true := by decide +kernel
private theorem check_109 : covered 109 (rows 109) = true := by decide +kernel
private theorem check_113 : covered 113 (rows 113) = true := by decide +kernel
private theorem check_127 : covered 127 (rows 127) = true := by decide +kernel
private theorem check_131 : covered 131 (rows 131) = true := by decide +kernel
private theorem check_137 : covered 137 (rows 137) = true := by decide +kernel
private theorem check_139 : covered 139 (rows 139) = true := by decide +kernel
private theorem check_149 : covered 149 (rows 149) = true := by decide +kernel
private theorem check_151 : covered 151 (rows 151) = true := by decide +kernel
private theorem check_157 : covered 157 (rows 157) = true := by decide +kernel
private theorem check_163 : covered 163 (rows 163) = true := by decide +kernel
private theorem check_167 : covered 167 (rows 167) = true := by decide +kernel
private theorem check_173 : covered 173 (rows 173) = true := by decide +kernel
private theorem check_179 : covered 179 (rows 179) = true := by decide +kernel
private theorem check_181 : covered 181 (rows 181) = true := by decide +kernel
private theorem check_191 : covered 191 (rows 191) = true := by decide +kernel
private theorem check_193 : covered 193 (rows 193) = true := by decide +kernel
private theorem check_197 : covered 197 (rows 197) = true := by decide +kernel
private theorem check_199 : covered 199 (rows 199) = true := by decide +kernel

theorem all_rows {p : ℕ} (hp : p ∈ primes) : covered p (rows p) = true := by
  simp [primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_7
  · exact check_13
  · exact check_17
  · exact check_19
  · exact check_23
  · exact check_29
  · exact check_31
  · exact check_37
  · exact check_41
  · exact check_43
  · exact check_47
  · exact check_53
  · exact check_59
  · exact check_61
  · exact check_67
  · exact check_71
  · exact check_73
  · exact check_79
  · exact check_83
  · exact check_89
  · exact check_97
  · exact check_101
  · exact check_103
  · exact check_107
  · exact check_109
  · exact check_113
  · exact check_127
  · exact check_131
  · exact check_137
  · exact check_139
  · exact check_149
  · exact check_151
  · exact check_157
  · exact check_163
  · exact check_167
  · exact check_173
  · exact check_179
  · exact check_181
  · exact check_191
  · exact check_193
  · exact check_197
  · exact check_199

theorem small_place {p n : ℕ} (hlo : 7 ≤ p) (hhi : p ≤ 200)
    (hne : p ≠ 11) (hp : p.Prime) (hn : n < p) :
    ∃ r ∈ rows p, valid p r = true ∧
      ∃ scale : ℕ, 0 < scale ∧ scale < p ∧ r.level*scale^3%p = n := by
  have hm := small_primes ⟨p, by omega⟩ hlo hne hp
  have h := all_rows hm
  simp only [covered, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨r, hr, hs⟩ := List.any_eq_true.mp (h.2 n (List.mem_range.mpr hn))
  obtain ⟨a, ha, hv⟩ := List.any_eq_true.mp hs
  have bound := List.mem_range.mp ha
  exact ⟨r, hr, h.1 r hr, a+1, by omega, by omega, beq_iff_eq.mp hv⟩

end ThreeCubesResearch.RadialUniversalSummand11

#print axioms ThreeCubesResearch.RadialUniversalSummand11.small_place
