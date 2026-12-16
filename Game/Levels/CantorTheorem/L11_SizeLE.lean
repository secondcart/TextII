import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 11
Title "冪集合の濃度は元の集合以上"

Introduction "
a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

ここで示すのは `TextII.SizeLE α (Set α)` です。
"

/-- 冪集合の濃度は元の集合以上。 -/
Statement (α : Type*) : TextII.SizeLE α (Set α) := by
  Hint (strict := true) "一元集合への Embedding を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.cantorSingletonEmbedding {α}⟩`"
  exact ⟨TextII.cantorSingletonEmbedding α⟩

NewDefinition TextII.cantorSingletonEmbedding

Conclusion "
### 証明を振り返る
各元をその一点集合に送る写像は単射です。したがって元の集合の濃度は冪集合の濃度以下になります。
"
