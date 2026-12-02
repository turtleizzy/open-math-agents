import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat

namespace ThreeCubesResearch.DegreeFiveCenteredEquations

def zero1 (a v w z : ℚ) : ℚ :=
  -81 * a ^ 5 + 324 * a ^ 4 * v - 486 * a ^ 3 * v ^ 2 - 648 * a ^ 3 * z + 324 * a ^ 2 * v ^ 3 + 1296 * a ^ 2 * v * z + 972 * a ^ 2 * w ^ 2 - 16 * a ^ 2 - 81 * a * v ^ 4 - 648 * a * v ^ 2 * z - 648 * a * v * w ^ 2 - 1296 * a * z ^ 2 - 324 * v ^ 2 * w ^ 2 + 1728 * v * z ^ 2 + 1728 * w ^ 2 * z

def zero2 (a v w z : ℚ) : ℚ :=
  -21 * a ^ 3 * w + 57 * a ^ 2 * v * w - 27 * a * v ^ 2 * w - 36 * a * w * z - 9 * v ^ 3 * w + 60 * v * w * z + 16 * w ^ 3

def zero3 (a v w z : ℚ) : ℚ :=
  135 * a ^ 4 - 756 * a ^ 3 * v + 1026 * a ^ 2 * v ^ 2 + 216 * a ^ 2 * z - 324 * a * v ^ 3 - 1296 * a * v * z - 16 * a - 81 * v ^ 4 + 1080 * v ^ 2 * z + 432 * v * w ^ 2 + 432 * z ^ 2

def zero4 (a v w z : ℚ) : ℚ :=
  3 * a ^ 2 * w - 2 * a * v * w - v ^ 2 * w + 4 * w * z

def zero5 (a v w z : ℚ) : ℚ :=
  -135 * a ^ 3 + 243 * a ^ 2 * v - 81 * a * v ^ 2 - 324 * a * z - 27 * v ^ 3 + 324 * v * z + 162 * w ^ 2 - 2

def ZeroChart (a v w z : ℚ) : Prop :=
  zero1 a v w z = 0 ∧
  zero2 a v w z = 0 ∧
  zero3 a v w z = 0 ∧
  zero4 a v w z = 0 ∧
  zero5 a v w z = 0

def nonzero1 (a v w z : ℚ) : ℚ :=
  37888 * a ^ 5 - 61440 * a ^ 4 * v - 3840 * a ^ 4 + 6144 * a ^ 3 * v ^ 2 - 36864 * a ^ 3 * v - 6144 * a ^ 3 * w + 73728 * a ^ 3 * z + 2176 * a ^ 3 + 20480 * a ^ 2 * v ^ 3 - 13824 * a ^ 2 * v ^ 2 + 116736 * a ^ 2 * v * w - 49152 * a ^ 2 * v * z + 6144 * a ^ 2 * v - 12288 * a ^ 2 * w ^ 2 - 10752 * a ^ 2 * w + 43008 * a ^ 2 * z - 736 * a ^ 2 - 3072 * a * v ^ 4 + 6144 * a * v ^ 3 - 18432 * a * v ^ 2 * w - 24576 * a * v ^ 2 * z - 2944 * a * v ^ 2 - 24576 * a * v * w ^ 2 + 7168 * a * v * w + 512 * a * v - 6144 * a * w ^ 2 - 73728 * a * w * z - 640 * a * w - 49152 * a * z ^ 2 - 512 * a * z - 28 * a - 768 * v ^ 4 + 6144 * v ^ 3 * w + 768 * v ^ 3 - 12288 * v ^ 2 * w ^ 2 - 4608 * v ^ 2 * w + 6144 * v ^ 2 * z - 288 * v ^ 2 + 6144 * v * w ^ 2 - 24576 * v * w * z + 1152 * v * w + 65536 * v * z ^ 2 - 3072 * v * z + 48 * v + 65536 * w ^ 2 * z - 768 * w ^ 2 + 6144 * w * z - 96 * w - 12288 * z ^ 2 + 384 * z - 3

def nonzero2 (a v w z : ℚ) : ℚ :=
  11520 * a ^ 4 - 43008 * a ^ 3 * v - 21504 * a ^ 3 * w - 7168 * a ^ 3 + 29184 * a ^ 2 * v ^ 2 + 58368 * a ^ 2 * v * w + 3840 * a ^ 2 * v + 17664 * a ^ 2 * w + 12288 * a ^ 2 * z - 480 * a ^ 2 - 27648 * a * v ^ 2 * w + 1536 * a * v ^ 2 - 4608 * a * v * w - 36864 * a * v * z - 768 * a * v - 18432 * a * w ^ 2 - 36864 * a * w * z + 1344 * a * w - 3072 * a * z + 96 * a + 2304 * v ^ 4 - 9216 * v ^ 3 * w - 2304 * v ^ 3 + 11520 * v ^ 2 * w + 864 * v ^ 2 - 18432 * v * w ^ 2 + 61440 * v * w * z - 4032 * v * w - 144 * v + 16384 * w ^ 3 + 4608 * w ^ 2 - 9216 * w * z + 432 * w + 12288 * z ^ 2 + 9

def nonzero3 (a v w z : ℚ) : ℚ :=
  11520 * a ^ 4 - 25600 * a ^ 3 * v - 14080 * a ^ 3 + 15872 * a ^ 2 * v ^ 2 + 5888 * a ^ 2 * v + 22528 * a ^ 2 * w + 26624 * a ^ 2 * z + 608 * a ^ 2 - 1024 * a * v ^ 3 - 2304 * a * v ^ 2 - 36864 * a * v * z + 1344 * a * v - 12288 * a * w ^ 2 - 3072 * a * w - 3072 * a * z - 176 * a - 768 * v ^ 4 + 2304 * v ^ 3 - 6144 * v ^ 2 * w + 10240 * v ^ 2 * z - 1184 * v ^ 2 + 4096 * v * w ^ 2 + 2048 * v * w - 3072 * v * z + 208 * v + 8192 * w * z - 128 * w + 4096 * z ^ 2 + 128 * z - 11

def nonzero4 (a v w z : ℚ) : ℚ :=
  -160 * a ^ 3 + 192 * a ^ 2 * v + 96 * a ^ 2 * w + 32 * a ^ 2 - 32 * a * v ^ 2 - 64 * a * v * w + 16 * a * v - 80 * a * w - 256 * a * z - 2 * a - 32 * v ^ 2 * w + 16 * v ^ 2 - 48 * v * w + 128 * v * z - 8 * v + 64 * w ^ 2 + 128 * w * z + 14 * w - 32 * z + 1

def shape (a v w z : ℚ) : ℚ :=
  -320 * a ^ 3 + 576 * a ^ 2 * v + 144 * a ^ 2 - 192 * a * v ^ 2 + 96 * a * v - 384 * a * w - 768 * a * z - 12 * a - 64 * v ^ 3 + 144 * v ^ 2 - 384 * v * w + 768 * v * z - 60 * v + 384 * w ^ 2 + 96 * w - 192 * z + 7

def NonzeroChart (a v w z : ℚ) : Prop :=
  shape a v w z ≠ 0 ∧
  nonzero1 a v w z = 0 ∧
  nonzero2 a v w z = 0 ∧
  nonzero3 a v w z = 0 ∧
  nonzero4 a v w z = 0

end ThreeCubesResearch.DegreeFiveCenteredEquations
