import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk08

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_108 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 108).take 1) ((missIds_08.drop 108).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 108).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 108).take 1)) = true := by decide +kernel
theorem swCC_08_108 : ∀ c ∈ ((chunk08.certs.drop 108).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_108).1).1
theorem swF1_08_108 : ∀ c ∈ ((chunk08.certs.drop 108).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_108).1).2
theorem swF1R_08_108 : ∀ c ∈ ((chunk08.certs.drop 108).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_108).2

private theorem t_109 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 109).take 1) ((missIds_08.drop 109).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 109).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 109).take 1)) = true := by decide +kernel
theorem swCC_08_109 : ∀ c ∈ ((chunk08.certs.drop 109).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_109).1).1
theorem swF1_08_109 : ∀ c ∈ ((chunk08.certs.drop 109).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_109).1).2
theorem swF1R_08_109 : ∀ c ∈ ((chunk08.certs.drop 109).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_109).2

private theorem t_110 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 110).take 1) ((missIds_08.drop 110).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 110).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 110).take 1)) = true := by decide +kernel
theorem swCC_08_110 : ∀ c ∈ ((chunk08.certs.drop 110).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_110).1).1
theorem swF1_08_110 : ∀ c ∈ ((chunk08.certs.drop 110).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_110).1).2
theorem swF1R_08_110 : ∀ c ∈ ((chunk08.certs.drop 110).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_110).2

private theorem t_111 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 111).take 1) ((missIds_08.drop 111).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 111).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 111).take 1)) = true := by decide +kernel
theorem swCC_08_111 : ∀ c ∈ ((chunk08.certs.drop 111).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_111).1).1
theorem swF1_08_111 : ∀ c ∈ ((chunk08.certs.drop 111).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_111).1).2
theorem swF1R_08_111 : ∀ c ∈ ((chunk08.certs.drop 111).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_111).2

private theorem t_112 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 112).take 1) ((missIds_08.drop 112).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 112).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 112).take 1)) = true := by decide +kernel
theorem swCC_08_112 : ∀ c ∈ ((chunk08.certs.drop 112).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_112).1).1
theorem swF1_08_112 : ∀ c ∈ ((chunk08.certs.drop 112).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_112).1).2
theorem swF1R_08_112 : ∀ c ∈ ((chunk08.certs.drop 112).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_112).2

private theorem t_113 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 113).take 1) ((missIds_08.drop 113).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 113).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 113).take 1)) = true := by decide +kernel
theorem swCC_08_113 : ∀ c ∈ ((chunk08.certs.drop 113).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_113).1).1
theorem swF1_08_113 : ∀ c ∈ ((chunk08.certs.drop 113).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_113).1).2
theorem swF1R_08_113 : ∀ c ∈ ((chunk08.certs.drop 113).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_113).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
