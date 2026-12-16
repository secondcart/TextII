import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 8
Title "教科書の可算性との整合性"

Introduction "教科書の可算性との整合性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 教科書の可算性との整合性。 -/
Statement (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  Hint "同値の二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "可算性を仮定します。"
  Hint (hidden := true) "入力例：`intro hc`。変数名は画面に合わせてください。"
  intro hc
  Hint "可算性を局所型クラスとして利用します。"
  Hint (hidden := true) "入力例：`letI : Countable α := hc`。変数名は画面に合わせてください。"
  letI : Countable α := hc
  Hint "有限か無限かで分けます。"
  Hint (hidden := true) "入力例：`rcases finite_or_infinite α with hf | hi`。変数名は画面に合わせてください。"
  rcases finite_or_infinite α with hf | hi
  Hint "有限の場合は左の選言です。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "有限性は仮定そのものです。"
  Hint (hidden := true) "入力例：`exact hf`。変数名は画面に合わせてください。"
  exact hf
  Hint "無限の場合は可算無限性を示します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "無限性を局所型クラスに登録します。"
  Hint (hidden := true) "入力例：`letI : Infinite α := hi`。変数名は画面に合わせてください。"
  letI : Infinite α := hi
  Hint "可算かつ無限の結果を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.countablyInfiniteOfCountable α`。変数名は画面に合わせてください。"
  exact TextII.countablyInfiniteOfCountable α
  Hint "逆方向では選言を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "有限または可算無限に分けます。"
  Hint (hidden := true) "入力例：`rcases h with hf | hi`。変数名は画面に合わせてください。"
  rcases h with hf | hi
  Hint "有限性を局所型クラスに登録します。"
  Hint (hidden := true) "入力例：`letI : Finite α := hf`。変数名は画面に合わせてください。"
  letI : Finite α := hf
  Hint "有限型は可算であるインスタンスを探します。"
  Hint (hidden := true) "入力例：`infer_instance`。変数名は画面に合わせてください。"
  infer_instance
  Hint "可算無限なら可算です。"
  Hint (hidden := true) "入力例：`exact TextII.countablyInfiniteCountable α hi`。変数名は画面に合わせてください。"
  exact TextII.countablyInfiniteCountable α hi

NewTheorem finite_or_infinite TextII.countablyInfiniteCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の二方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 可算性を仮定します。 Lean：`intro hc`\n3. 現在のゴールに対応する証明操作を行う。 可算性を局所型クラスとして利用します。 Lean：`letI : Countable α := hc`\n4. 仮定を分解し、必要な証人や条件を取り出す。 有限か無限かで分けます。 Lean：`rcases finite_or_infinite α with hf | hi`\n5. 選言の左側を示す。 有限の場合は左の選言です。 Lean：`left`\n6. 得られた証明を現在の結論に適用する。 有限性は仮定そのものです。 Lean：`exact hf`\n7. 選言の右側を示す。 無限の場合は可算無限性を示します。 Lean：`right`\n8. 現在のゴールに対応する証明操作を行う。 無限性を局所型クラスに登録します。 Lean：`letI : Infinite α := hi`\n9. 得られた証明を現在の結論に適用する。 可算かつ無限の結果を利用します。 Lean：`exact TextII.countablyInfiniteOfCountable α`\n10. 仮定を置くか、任意の対象を固定する。 逆方向では選言を仮定します。 Lean：`intro h`\n11. 仮定を分解し、必要な証人や条件を取り出す。 有限または可算無限に分けます。 Lean：`rcases h with hf | hi`\n12. 現在のゴールに対応する証明操作を行う。 有限性を局所型クラスに登録します。 Lean：`letI : Finite α := hf`\n13. 現在のゴールに対応する証明操作を行う。 有限型は可算であるインスタンスを探します。 Lean：`infer_instance`\n14. 得られた証明を現在の結論に適用する。 可算無限なら可算です。 Lean：`exact TextII.countablyInfiniteCountable α hi`"
