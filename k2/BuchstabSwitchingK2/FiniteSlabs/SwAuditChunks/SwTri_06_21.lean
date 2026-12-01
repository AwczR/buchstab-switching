import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk06

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_126 : (checkCellSlice inv128Val 6 32 16 ((chunk06.certs.drop 126).take 1) ((missIds_06.drop 126).take 1) && checkCellF1Slice inv128Val 6 32 16 ((chunk06.certs.drop 126).take 1) && checkCellF1RoundedSlice inv128Val 6 32 16 ((chunk06.certs.drop 126).take 1)) = true := by decide +kernel
theorem swCC_06_126 : ∀ c ∈ ((chunk06.certs.drop 126).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_126).1).1
theorem swF1_06_126 : ∀ c ∈ ((chunk06.certs.drop 126).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_126).1).2
theorem swF1R_06_126 : ∀ c ∈ ((chunk06.certs.drop 126).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_126).2

private theorem t_127 : (checkCellSlice inv128Val 6 32 16 ((chunk06.certs.drop 127).take 1) ((missIds_06.drop 127).take 1) && checkCellF1Slice inv128Val 6 32 16 ((chunk06.certs.drop 127).take 1) && checkCellF1RoundedSlice inv128Val 6 32 16 ((chunk06.certs.drop 127).take 1)) = true := by decide +kernel
theorem swCC_06_127 : ∀ c ∈ ((chunk06.certs.drop 127).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_127).1).1
theorem swF1_06_127 : ∀ c ∈ ((chunk06.certs.drop 127).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_127).1).2
theorem swF1R_06_127 : ∀ c ∈ ((chunk06.certs.drop 127).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_127).2

private theorem t_128 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 128).take 1) ((missIds_06.drop 128).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 128).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 128).take 1)) = true := by decide +kernel
theorem swCC_06_128 : ∀ c ∈ ((chunk06.certs.drop 128).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_128).1).1
theorem swF1_06_128 : ∀ c ∈ ((chunk06.certs.drop 128).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_128).1).2
theorem swF1R_06_128 : ∀ c ∈ ((chunk06.certs.drop 128).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_128).2

private theorem t_129 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 129).take 1) ((missIds_06.drop 129).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 129).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 129).take 1)) = true := by decide +kernel
theorem swCC_06_129 : ∀ c ∈ ((chunk06.certs.drop 129).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_129).1).1
theorem swF1_06_129 : ∀ c ∈ ((chunk06.certs.drop 129).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_129).1).2
theorem swF1R_06_129 : ∀ c ∈ ((chunk06.certs.drop 129).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_129).2

private theorem t_130 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 130).take 1) ((missIds_06.drop 130).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 130).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 130).take 1)) = true := by decide +kernel
theorem swCC_06_130 : ∀ c ∈ ((chunk06.certs.drop 130).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_130).1).1
theorem swF1_06_130 : ∀ c ∈ ((chunk06.certs.drop 130).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_130).1).2
theorem swF1R_06_130 : ∀ c ∈ ((chunk06.certs.drop 130).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_130).2

private theorem t_131 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 131).take 1) ((missIds_06.drop 131).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 131).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 131).take 1)) = true := by decide +kernel
theorem swCC_06_131 : ∀ c ∈ ((chunk06.certs.drop 131).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_131).1).1
theorem swF1_06_131 : ∀ c ∈ ((chunk06.certs.drop 131).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_131).1).2
theorem swF1R_06_131 : ∀ c ∈ ((chunk06.certs.drop 131).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_131).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
