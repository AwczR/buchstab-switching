import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_30 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 30).take 1) ((missIds_02.drop 30).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 30).take 1)) = true := by decide +kernel
theorem swCC_02_30 : ∀ c ∈ ((chunk02.certs.drop 30).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_30).1
theorem swF1R_02_30 : ∀ c ∈ ((chunk02.certs.drop 30).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_30).2

private theorem t_31 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 31).take 1) ((missIds_02.drop 31).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 31).take 1)) = true := by decide +kernel
theorem swCC_02_31 : ∀ c ∈ ((chunk02.certs.drop 31).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_31).1
theorem swF1R_02_31 : ∀ c ∈ ((chunk02.certs.drop 31).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_31).2

private theorem t_32 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 32).take 1) ((missIds_02.drop 32).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 32).take 1)) = true := by decide +kernel
theorem swCC_02_32 : ∀ c ∈ ((chunk02.certs.drop 32).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_32).1
theorem swF1R_02_32 : ∀ c ∈ ((chunk02.certs.drop 32).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_32).2

private theorem t_33 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 33).take 1) ((missIds_02.drop 33).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 33).take 1)) = true := by decide +kernel
theorem swCC_02_33 : ∀ c ∈ ((chunk02.certs.drop 33).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_33).1
theorem swF1R_02_33 : ∀ c ∈ ((chunk02.certs.drop 33).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_33).2

private theorem t_34 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 34).take 1) ((missIds_02.drop 34).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 34).take 1)) = true := by decide +kernel
theorem swCC_02_34 : ∀ c ∈ ((chunk02.certs.drop 34).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_34).1
theorem swF1R_02_34 : ∀ c ∈ ((chunk02.certs.drop 34).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_34).2

private theorem t_35 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 35).take 1) ((missIds_02.drop 35).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 35).take 1)) = true := by decide +kernel
theorem swCC_02_35 : ∀ c ∈ ((chunk02.certs.drop 35).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_35).1
theorem swF1R_02_35 : ∀ c ∈ ((chunk02.certs.drop 35).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_35).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
