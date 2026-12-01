import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_60 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 60).take 1) ((missIds_01.drop 60).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 60).take 1)) = true := by decide +kernel
theorem swCC_01_60 : ∀ c ∈ ((chunk01.certs.drop 60).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_60).1
theorem swF1R_01_60 : ∀ c ∈ ((chunk01.certs.drop 60).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_60).2

private theorem t_61 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 61).take 1) ((missIds_01.drop 61).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 61).take 1)) = true := by decide +kernel
theorem swCC_01_61 : ∀ c ∈ ((chunk01.certs.drop 61).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_61).1
theorem swF1R_01_61 : ∀ c ∈ ((chunk01.certs.drop 61).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_61).2

private theorem t_62 : (checkCellSlice inv128Val 1 64 32 ((chunk01.certs.drop 62).take 1) ((missIds_01.drop 62).take 1) && checkCellF1RoundedSlice inv128Val 1 64 32 ((chunk01.certs.drop 62).take 1)) = true := by decide +kernel
theorem swCC_01_62 : ∀ c ∈ ((chunk01.certs.drop 62).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_62).1
theorem swF1R_01_62 : ∀ c ∈ ((chunk01.certs.drop 62).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_62).2

private theorem t_63 : (checkCellSlice inv128Val 1 64 32 ((chunk01.certs.drop 63).take 1) ((missIds_01.drop 63).take 1) && checkCellF1RoundedSlice inv128Val 1 64 32 ((chunk01.certs.drop 63).take 1)) = true := by decide +kernel
theorem swCC_01_63 : ∀ c ∈ ((chunk01.certs.drop 63).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_63).1
theorem swF1R_01_63 : ∀ c ∈ ((chunk01.certs.drop 63).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_63).2

private theorem t_64 : (checkCellSlice inv128Val 1 64 32 ((chunk01.certs.drop 64).take 1) ((missIds_01.drop 64).take 1) && checkCellF1RoundedSlice inv128Val 1 64 32 ((chunk01.certs.drop 64).take 1)) = true := by decide +kernel
theorem swCC_01_64 : ∀ c ∈ ((chunk01.certs.drop 64).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_64).1
theorem swF1R_01_64 : ∀ c ∈ ((chunk01.certs.drop 64).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_64).2

private theorem t_65 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 65).take 1) ((missIds_01.drop 65).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 65).take 1)) = true := by decide +kernel
theorem swCC_01_65 : ∀ c ∈ ((chunk01.certs.drop 65).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_65).1
theorem swF1R_01_65 : ∀ c ∈ ((chunk01.certs.drop 65).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_65).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
