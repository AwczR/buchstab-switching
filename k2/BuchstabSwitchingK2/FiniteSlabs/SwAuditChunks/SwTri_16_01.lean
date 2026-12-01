import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_6 : (checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 6).take 1) [] && checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 6).take 1) && checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 6).take 1)) = true := by decide +kernel
theorem swCC_16_6 : ∀ c ∈ ((chunk16.certs.drop 6).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_6).1).1
theorem swF1_16_6 : ∀ c ∈ ((chunk16.certs.drop 6).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_6).1).2
theorem swF1R_16_6 : ∀ c ∈ ((chunk16.certs.drop 6).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_6).2

private theorem t_7 : (checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 7).take 1) [] && checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 7).take 1) && checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 7).take 1)) = true := by decide +kernel
theorem swCC_16_7 : ∀ c ∈ ((chunk16.certs.drop 7).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_7).1).1
theorem swF1_16_7 : ∀ c ∈ ((chunk16.certs.drop 7).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_7).1).2
theorem swF1R_16_7 : ∀ c ∈ ((chunk16.certs.drop 7).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_7).2

private theorem t_8 : (checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 8).take 1) [] && checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 8).take 1) && checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 8).take 1)) = true := by decide +kernel
theorem swCC_16_8 : ∀ c ∈ ((chunk16.certs.drop 8).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_8).1).1
theorem swF1_16_8 : ∀ c ∈ ((chunk16.certs.drop 8).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_8).1).2
theorem swF1R_16_8 : ∀ c ∈ ((chunk16.certs.drop 8).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_8).2

private theorem t_9 : (checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 9).take 1) [] && checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 9).take 1) && checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 9).take 1)) = true := by decide +kernel
theorem swCC_16_9 : ∀ c ∈ ((chunk16.certs.drop 9).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_9).1).1
theorem swF1_16_9 : ∀ c ∈ ((chunk16.certs.drop 9).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_9).1).2
theorem swF1R_16_9 : ∀ c ∈ ((chunk16.certs.drop 9).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_9).2

private theorem t_10 : (checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 10).take 1) [] && checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 10).take 1) && checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 10).take 1)) = true := by decide +kernel
theorem swCC_16_10 : ∀ c ∈ ((chunk16.certs.drop 10).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_10).1).1
theorem swF1_16_10 : ∀ c ∈ ((chunk16.certs.drop 10).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_10).1).2
theorem swF1R_16_10 : ∀ c ∈ ((chunk16.certs.drop 10).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_10).2

private theorem t_11 : (checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 11).take 1) [] && checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 11).take 1) && checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 11).take 1)) = true := by decide +kernel
theorem swCC_16_11 : ∀ c ∈ ((chunk16.certs.drop 11).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_11).1).1
theorem swF1_16_11 : ∀ c ∈ ((chunk16.certs.drop 11).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_11).1).2
theorem swF1R_16_11 : ∀ c ∈ ((chunk16.certs.drop 11).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_11).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
