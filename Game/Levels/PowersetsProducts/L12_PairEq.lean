import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 12
Title "順序対の等号と成分の等号"

Introduction "順序対が等しいことは、対応する二成分がそれぞれ等しいことと同値です。congrArg f h は等号 h の両辺に関数 f を適用します。"

/-- 順序対の等号と成分の等号。表示された命題を証明してください。 -/
Statement {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  Hint "両方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "順序対の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二つの成分の等号を別々に証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "第一成分を取り出す関数を h の両辺に適用します。"
  Hint (hidden := true) "入力例：`exact congrArg (fun p : α × β => p.1) h`。変数名は画面に合わせてください。"
  exact congrArg (fun p : α × β => p.1) h
  Hint "第二成分を取り出す関数を h の両辺に適用します。"
  Hint (hidden := true) "入力例：`exact congrArg (fun p : α × β => p.2) h`。変数名は画面に合わせてください。"
  exact congrArg (fun p : α × β => p.2) h
  Hint "逆方向では成分ごとの等号が仮定です。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "連言を二つの等号に分解します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨hac, hbd⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨hac, hbd⟩
  Hint "c を a に置き換えます。"
  Hint (hidden := true) "入力例：`subst c`。変数名は画面に合わせてください。"
  subst c
  Hint "d を b に置き換えます。"
  Hint (hidden := true) "入力例：`subst d`。変数名は画面に合わせてください。"
  subst d
  Hint "同じ順序対どうしの等号です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem congrArg

Conclusion "集合の等号とは異なり、順序対の等号は成分を比較します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 両方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 順序対の等号を仮定します。 Lean：`intro h`\n3. 結論を構成する条件を個別に示す。 二つの成分の等号を別々に証明します。 Lean：`constructor`\n4. 得られた証明を現在の結論に適用する。 第一成分を取り出す関数を h の両辺に適用します。 Lean：`exact congrArg (fun p : α × β => p.1) h`\n5. 得られた証明を現在の結論に適用する。 第二成分を取り出す関数を h の両辺に適用します。 Lean：`exact congrArg (fun p : α × β => p.2) h`\n6. 仮定を置くか、任意の対象を固定する。 逆方向では成分ごとの等号が仮定です。 Lean：`intro h`\n7. 仮定を分解し、必要な証人や条件を取り出す。 連言を二つの等号に分解します。 Lean：`rcases h with ⟨hac, hbd⟩`\n8. 等しい対象を置き換える。 c を a に置き換えます。 Lean：`subst c`\n9. 等しい対象を置き換える。 d を b に置き換えます。 Lean：`subst d`\n10. 両辺が定義上等しいことを確認する。 同じ順序対どうしの等号です。 Lean：`rfl`"
