import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_108 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 108).take 1) ((missIds_02.drop 108).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 108).take 1)) = true := by decide +kernel
theorem swCC_02_108 : ∀ c ∈ ((chunk02.certs.drop 108).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_108).1
theorem swF1R_02_108 : ∀ c ∈ ((chunk02.certs.drop 108).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_108).2

private theorem t_109 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 109).take 1) ((missIds_02.drop 109).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 109).take 1)) = true := by decide +kernel
theorem swCC_02_109 : ∀ c ∈ ((chunk02.certs.drop 109).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_109).1
theorem swF1R_02_109 : ∀ c ∈ ((chunk02.certs.drop 109).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_109).2

private theorem t_110 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 110).take 1) ((missIds_02.drop 110).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 110).take 1)) = true := by decide +kernel
theorem swCC_02_110 : ∀ c ∈ ((chunk02.certs.drop 110).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_110).1
theorem swF1R_02_110 : ∀ c ∈ ((chunk02.certs.drop 110).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_110).2

private theorem t_111 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 111).take 1) ((missIds_02.drop 111).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 111).take 1)) = true := by decide +kernel
theorem swCC_02_111 : ∀ c ∈ ((chunk02.certs.drop 111).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_111).1
theorem swF1R_02_111 : ∀ c ∈ ((chunk02.certs.drop 111).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_111).2

private theorem t_112 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 112).take 1) ((missIds_02.drop 112).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 112).take 1)) = true := by decide +kernel
theorem swCC_02_112 : ∀ c ∈ ((chunk02.certs.drop 112).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_112).1
theorem swF1R_02_112 : ∀ c ∈ ((chunk02.certs.drop 112).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_112).2

private theorem t_113 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 113).take 1) ((missIds_02.drop 113).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 113).take 1)) = true := by decide +kernel
theorem swCC_02_113 : ∀ c ∈ ((chunk02.certs.drop 113).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_113).1
theorem swF1R_02_113 : ∀ c ∈ ((chunk02.certs.drop 113).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_113).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
