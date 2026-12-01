import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_126 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 126).take 1) ((missIds_07.drop 126).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 126).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 126).take 1)) = true := by decide +kernel
theorem swCC_07_126 : ∀ c ∈ ((chunk07.certs.drop 126).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_126).1).1
theorem swF1_07_126 : ∀ c ∈ ((chunk07.certs.drop 126).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_126).1).2
theorem swF1R_07_126 : ∀ c ∈ ((chunk07.certs.drop 126).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_126).2

private theorem t_127 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 127).take 1) ((missIds_07.drop 127).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 127).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 127).take 1)) = true := by decide +kernel
theorem swCC_07_127 : ∀ c ∈ ((chunk07.certs.drop 127).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_127).1).1
theorem swF1_07_127 : ∀ c ∈ ((chunk07.certs.drop 127).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_127).1).2
theorem swF1R_07_127 : ∀ c ∈ ((chunk07.certs.drop 127).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_127).2

private theorem t_128 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 128).take 1) ((missIds_07.drop 128).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 128).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 128).take 1)) = true := by decide +kernel
theorem swCC_07_128 : ∀ c ∈ ((chunk07.certs.drop 128).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_128).1).1
theorem swF1_07_128 : ∀ c ∈ ((chunk07.certs.drop 128).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_128).1).2
theorem swF1R_07_128 : ∀ c ∈ ((chunk07.certs.drop 128).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_128).2

private theorem t_129 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 129).take 1) ((missIds_07.drop 129).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 129).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 129).take 1)) = true := by decide +kernel
theorem swCC_07_129 : ∀ c ∈ ((chunk07.certs.drop 129).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_129).1).1
theorem swF1_07_129 : ∀ c ∈ ((chunk07.certs.drop 129).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_129).1).2
theorem swF1R_07_129 : ∀ c ∈ ((chunk07.certs.drop 129).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_129).2

private theorem t_130 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 130).take 1) ((missIds_07.drop 130).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 130).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 130).take 1)) = true := by decide +kernel
theorem swCC_07_130 : ∀ c ∈ ((chunk07.certs.drop 130).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_130).1).1
theorem swF1_07_130 : ∀ c ∈ ((chunk07.certs.drop 130).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_130).1).2
theorem swF1R_07_130 : ∀ c ∈ ((chunk07.certs.drop 130).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_130).2

private theorem t_131 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 131).take 1) ((missIds_07.drop 131).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 131).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 131).take 1)) = true := by decide +kernel
theorem swCC_07_131 : ∀ c ∈ ((chunk07.certs.drop 131).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_131).1).1
theorem swF1_07_131 : ∀ c ∈ ((chunk07.certs.drop 131).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_131).1).2
theorem swF1R_07_131 : ∀ c ∈ ((chunk07.certs.drop 131).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_131).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
