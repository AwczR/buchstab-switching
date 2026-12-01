import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_0 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 0).take 1) ((missIds_02.drop 0).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 0).take 1)) = true := by decide +kernel
theorem swCC_02_0 : ∀ c ∈ ((chunk02.certs.drop 0).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_0).1
theorem swF1R_02_0 : ∀ c ∈ ((chunk02.certs.drop 0).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_0).2

private theorem t_1 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 1).take 1) ((missIds_02.drop 1).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 1).take 1)) = true := by decide +kernel
theorem swCC_02_1 : ∀ c ∈ ((chunk02.certs.drop 1).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_1).1
theorem swF1R_02_1 : ∀ c ∈ ((chunk02.certs.drop 1).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_1).2

private theorem t_2 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 2).take 1) ((missIds_02.drop 2).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 2).take 1)) = true := by decide +kernel
theorem swCC_02_2 : ∀ c ∈ ((chunk02.certs.drop 2).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_2).1
theorem swF1R_02_2 : ∀ c ∈ ((chunk02.certs.drop 2).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_2).2

private theorem t_3 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 3).take 1) ((missIds_02.drop 3).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 3).take 1)) = true := by decide +kernel
theorem swCC_02_3 : ∀ c ∈ ((chunk02.certs.drop 3).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_3).1
theorem swF1R_02_3 : ∀ c ∈ ((chunk02.certs.drop 3).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_3).2

private theorem t_4 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 4).take 1) ((missIds_02.drop 4).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 4).take 1)) = true := by decide +kernel
theorem swCC_02_4 : ∀ c ∈ ((chunk02.certs.drop 4).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_4).1
theorem swF1R_02_4 : ∀ c ∈ ((chunk02.certs.drop 4).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_4).2

private theorem t_5 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 5).take 1) ((missIds_02.drop 5).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 5).take 1)) = true := by decide +kernel
theorem swCC_02_5 : ∀ c ∈ ((chunk02.certs.drop 5).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_5).1
theorem swF1R_02_5 : ∀ c ∈ ((chunk02.certs.drop 5).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_5).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
