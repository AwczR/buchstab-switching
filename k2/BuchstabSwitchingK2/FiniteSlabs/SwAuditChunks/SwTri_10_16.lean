import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_96 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 96).take 1) ((missIds_10.drop 96).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 96).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 96).take 1)) = true := by decide +kernel
theorem swCC_10_96 : ∀ c ∈ ((chunk10.certs.drop 96).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_96).1).1
theorem swF1_10_96 : ∀ c ∈ ((chunk10.certs.drop 96).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_96).1).2
theorem swF1R_10_96 : ∀ c ∈ ((chunk10.certs.drop 96).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_96).2

private theorem t_97 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 97).take 1) ((missIds_10.drop 97).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 97).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 97).take 1)) = true := by decide +kernel
theorem swCC_10_97 : ∀ c ∈ ((chunk10.certs.drop 97).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_97).1).1
theorem swF1_10_97 : ∀ c ∈ ((chunk10.certs.drop 97).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_97).1).2
theorem swF1R_10_97 : ∀ c ∈ ((chunk10.certs.drop 97).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_97).2

private theorem t_98 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 98).take 1) ((missIds_10.drop 98).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 98).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 98).take 1)) = true := by decide +kernel
theorem swCC_10_98 : ∀ c ∈ ((chunk10.certs.drop 98).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_98).1).1
theorem swF1_10_98 : ∀ c ∈ ((chunk10.certs.drop 98).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_98).1).2
theorem swF1R_10_98 : ∀ c ∈ ((chunk10.certs.drop 98).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_98).2

private theorem t_99 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 99).take 1) ((missIds_10.drop 99).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 99).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 99).take 1)) = true := by decide +kernel
theorem swCC_10_99 : ∀ c ∈ ((chunk10.certs.drop 99).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_99).1).1
theorem swF1_10_99 : ∀ c ∈ ((chunk10.certs.drop 99).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_99).1).2
theorem swF1R_10_99 : ∀ c ∈ ((chunk10.certs.drop 99).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_99).2

private theorem t_100 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 100).take 1) ((missIds_10.drop 100).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 100).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 100).take 1)) = true := by decide +kernel
theorem swCC_10_100 : ∀ c ∈ ((chunk10.certs.drop 100).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_100).1).1
theorem swF1_10_100 : ∀ c ∈ ((chunk10.certs.drop 100).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_100).1).2
theorem swF1R_10_100 : ∀ c ∈ ((chunk10.certs.drop 100).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_100).2

private theorem t_101 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 101).take 1) ((missIds_10.drop 101).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 101).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 101).take 1)) = true := by decide +kernel
theorem swCC_10_101 : ∀ c ∈ ((chunk10.certs.drop 101).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_101).1).1
theorem swF1_10_101 : ∀ c ∈ ((chunk10.certs.drop 101).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_101).1).2
theorem swF1R_10_101 : ∀ c ∈ ((chunk10.certs.drop 101).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_101).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
