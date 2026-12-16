import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 24
Title "具体例：R(A)=Aとなる場合"

Introduction "具体例：R(A)=Aとなる場合。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：R(A)=Aとなる場合。 -/
Statement : TextII.BoundedRussellSpec TextII.toyMem true true := by
  Hint "任意の対象 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "限定された Russell の条件を展開します。"
  Hint (hidden := true) "入力例：`change TextII.toyMem x true ↔ TextII.toyMem x true ∧ ¬ TextII.toyMem x x`。変数名は画面に合わせてください。"
  change TextII.toyMem x true ↔ TextII.toyMem x true ∧ ¬ TextII.toyMem x x
  Hint "同値の二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左辺の所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "所属と自己所属の否定を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨hx, TextII.toyNoSelf x⟩`。変数名は画面に合わせてください。"
  exact ⟨hx, TextII.toyNoSelf x⟩
  Hint "逆方向では連言を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "第一成分が必要な所属です。"
  Hint (hidden := true) "入力例：`exact hx.1`。変数名は画面に合わせてください。"
  exact hx.1

NewTheorem TextII.toyNoSelf

Conclusion "この小さな関係では A=true を選ぶと R も true で条件を満たします。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の対象 x を取ります。 Lean：`intro x`\n2. 定義上等しい具体的な式に読み替える。 限定された Russell の条件を展開します。 Lean：`change TextII.toyMem x true ↔ TextII.toyMem x true ∧ ¬ TextII.toyMem x x`\n3. 結論を構成する条件を個別に示す。 同値の二方向を証明します。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 左辺の所属を仮定します。 Lean：`intro hx`\n5. 得られた証明を現在の結論に適用する。 所属と自己所属の否定を組み合わせます。 Lean：`exact ⟨hx, TextII.toyNoSelf x⟩`\n6. 仮定を置くか、任意の対象を固定する。 逆方向では連言を仮定します。 Lean：`intro hx`\n7. 得られた証明を現在の結論に適用する。 第一成分が必要な所属です。 Lean：`exact hx.1`"
