import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_96 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 96).take 1) ((missIds_03.drop 96).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 96).take 1)) = true := by decide +kernel
theorem swCC_03_96 : ∀ c ∈ ((chunk03.certs.drop 96).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_96).1
theorem swF1R_03_96 : ∀ c ∈ ((chunk03.certs.drop 96).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_96).2

private theorem t_97 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 97).take 1) ((missIds_03.drop 97).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 97).take 1)) = true := by decide +kernel
theorem swCC_03_97 : ∀ c ∈ ((chunk03.certs.drop 97).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_97).1
theorem swF1R_03_97 : ∀ c ∈ ((chunk03.certs.drop 97).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_97).2

private theorem t_98 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 98).take 1) ((missIds_03.drop 98).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 98).take 1)) = true := by decide +kernel
theorem swCC_03_98 : ∀ c ∈ ((chunk03.certs.drop 98).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_98).1
theorem swF1R_03_98 : ∀ c ∈ ((chunk03.certs.drop 98).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_98).2

private theorem t_99 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 99).take 1) ((missIds_03.drop 99).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 99).take 1)) = true := by decide +kernel
theorem swCC_03_99 : ∀ c ∈ ((chunk03.certs.drop 99).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_99).1
theorem swF1R_03_99 : ∀ c ∈ ((chunk03.certs.drop 99).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_99).2

private theorem t_100 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 100).take 1) ((missIds_03.drop 100).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 100).take 1)) = true := by decide +kernel
theorem swCC_03_100 : ∀ c ∈ ((chunk03.certs.drop 100).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_100).1
theorem swF1R_03_100 : ∀ c ∈ ((chunk03.certs.drop 100).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_100).2

private theorem t_101 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 101).take 1) ((missIds_03.drop 101).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 101).take 1)) = true := by decide +kernel
theorem swCC_03_101 : ∀ c ∈ ((chunk03.certs.drop 101).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_101).1
theorem swF1R_03_101 : ∀ c ∈ ((chunk03.certs.drop 101).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_101).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
