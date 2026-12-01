import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk06

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_132 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 132).take 1) ((missIds_06.drop 132).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 132).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 132).take 1)) = true := by decide +kernel
theorem swCC_06_132 : ∀ c ∈ ((chunk06.certs.drop 132).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_132).1).1
theorem swF1_06_132 : ∀ c ∈ ((chunk06.certs.drop 132).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_132).1).2
theorem swF1R_06_132 : ∀ c ∈ ((chunk06.certs.drop 132).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_132).2

private theorem t_133 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 133).take 1) ((missIds_06.drop 133).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 133).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 133).take 1)) = true := by decide +kernel
theorem swCC_06_133 : ∀ c ∈ ((chunk06.certs.drop 133).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_133).1).1
theorem swF1_06_133 : ∀ c ∈ ((chunk06.certs.drop 133).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_133).1).2
theorem swF1R_06_133 : ∀ c ∈ ((chunk06.certs.drop 133).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_133).2

private theorem t_134 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 134).take 1) ((missIds_06.drop 134).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 134).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 134).take 1)) = true := by decide +kernel
theorem swCC_06_134 : ∀ c ∈ ((chunk06.certs.drop 134).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_134).1).1
theorem swF1_06_134 : ∀ c ∈ ((chunk06.certs.drop 134).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_134).1).2
theorem swF1R_06_134 : ∀ c ∈ ((chunk06.certs.drop 134).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_134).2

private theorem t_135 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 135).take 1) ((missIds_06.drop 135).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 135).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 135).take 1)) = true := by decide +kernel
theorem swCC_06_135 : ∀ c ∈ ((chunk06.certs.drop 135).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_135).1).1
theorem swF1_06_135 : ∀ c ∈ ((chunk06.certs.drop 135).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_135).1).2
theorem swF1R_06_135 : ∀ c ∈ ((chunk06.certs.drop 135).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_135).2

private theorem t_136 : (checkCellSlice inv128Val 6 16 32 ((chunk06.certs.drop 136).take 1) ((missIds_06.drop 136).take 1) && checkCellF1Slice inv128Val 6 16 32 ((chunk06.certs.drop 136).take 1) && checkCellF1RoundedSlice inv128Val 6 16 32 ((chunk06.certs.drop 136).take 1)) = true := by decide +kernel
theorem swCC_06_136 : ∀ c ∈ ((chunk06.certs.drop 136).take 1), CellCheckValid inv128Val 6 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_136).1).1
theorem swF1_06_136 : ∀ c ∈ ((chunk06.certs.drop 136).take 1), CellSmoothedF1Valid inv128Val 6 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_136).1).2
theorem swF1R_06_136 : ∀ c ∈ ((chunk06.certs.drop 136).take 1), CellSmoothedF1RoundedValid inv128Val 6 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_136).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
