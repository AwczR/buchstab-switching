import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk08

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_96 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 96).take 1) ((missIds_08.drop 96).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 96).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 96).take 1)) = true := by decide +kernel
theorem swCC_08_96 : ∀ c ∈ ((chunk08.certs.drop 96).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_96).1).1
theorem swF1_08_96 : ∀ c ∈ ((chunk08.certs.drop 96).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_96).1).2
theorem swF1R_08_96 : ∀ c ∈ ((chunk08.certs.drop 96).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_96).2

private theorem t_97 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 97).take 1) ((missIds_08.drop 97).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 97).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 97).take 1)) = true := by decide +kernel
theorem swCC_08_97 : ∀ c ∈ ((chunk08.certs.drop 97).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_97).1).1
theorem swF1_08_97 : ∀ c ∈ ((chunk08.certs.drop 97).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_97).1).2
theorem swF1R_08_97 : ∀ c ∈ ((chunk08.certs.drop 97).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_97).2

private theorem t_98 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 98).take 1) ((missIds_08.drop 98).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 98).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 98).take 1)) = true := by decide +kernel
theorem swCC_08_98 : ∀ c ∈ ((chunk08.certs.drop 98).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_98).1).1
theorem swF1_08_98 : ∀ c ∈ ((chunk08.certs.drop 98).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_98).1).2
theorem swF1R_08_98 : ∀ c ∈ ((chunk08.certs.drop 98).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_98).2

private theorem t_99 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 99).take 1) ((missIds_08.drop 99).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 99).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 99).take 1)) = true := by decide +kernel
theorem swCC_08_99 : ∀ c ∈ ((chunk08.certs.drop 99).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_99).1).1
theorem swF1_08_99 : ∀ c ∈ ((chunk08.certs.drop 99).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_99).1).2
theorem swF1R_08_99 : ∀ c ∈ ((chunk08.certs.drop 99).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_99).2

private theorem t_100 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 100).take 1) ((missIds_08.drop 100).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 100).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 100).take 1)) = true := by decide +kernel
theorem swCC_08_100 : ∀ c ∈ ((chunk08.certs.drop 100).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_100).1).1
theorem swF1_08_100 : ∀ c ∈ ((chunk08.certs.drop 100).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_100).1).2
theorem swF1R_08_100 : ∀ c ∈ ((chunk08.certs.drop 100).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_100).2

private theorem t_101 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 101).take 1) ((missIds_08.drop 101).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 101).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 101).take 1)) = true := by decide +kernel
theorem swCC_08_101 : ∀ c ∈ ((chunk08.certs.drop 101).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_101).1).1
theorem swF1_08_101 : ∀ c ∈ ((chunk08.certs.drop 101).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_101).1).2
theorem swF1R_08_101 : ∀ c ∈ ((chunk08.certs.drop 101).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_101).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
