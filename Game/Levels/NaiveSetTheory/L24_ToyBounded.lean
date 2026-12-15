import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 24
Title "具体例：R(A)=Aとなる場合"

Introduction "具体例：R(A)=Aとなる場合。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：R(A)=Aとなる場合。 -/
Statement : TextII.BoundedRussellSpec TextII.toyMem true true := by
  Hint "任意の対象 x を取ります。"
  intro x
  Hint "限定された Russell の条件を展開します。"
  change TextII.toyMem x true ↔ TextII.toyMem x true ∧ ¬ TextII.toyMem x x
  Hint "同値の二方向を証明します。"
  constructor
  Hint "左辺の所属を仮定します。"
  intro hx
  Hint "所属と自己所属の否定を組み合わせます。"
  exact ⟨hx, TextII.toyNoSelf x⟩
  Hint "逆方向では連言を仮定します。"
  intro hx
  Hint "第一成分が必要な所属です。"
  exact hx.1

NewTheorem TextII.toyNoSelf

Conclusion "この小さな関係では A=true を選ぶと R も true で条件を満たします。"
