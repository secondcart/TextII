import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 35
Title "自然数の濃度は実数の濃度より真に小さい"

Introduction "自然数の濃度は実数の濃度より真に小さい。\n\nこの問題の最初の方針：結論を構成する条件を個別に示す。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 自然数の濃度は実数の濃度より真に小さい。 -/
Statement : TextII.SizeLT ℕ ℝ := by
  Hint "SizeLT は単射の存在と全単射の不存在の連言です。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "自然数から実数への単射を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj`。変数名は画面に合わせてください。"
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "逆向きの単射が存在すれば実数は可算になり矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)`。変数名は画面に合わせてください。"
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

NewTheorem TextII.realsNotCountable TextII.natRealInj TextII.natRealStrict

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 SizeLT は単射の存在と全単射の不存在の連言です。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 自然数から実数への単射を利用します。 Lean：`exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj`\n3. 仮定を置くか、任意の対象を固定する。 全単射が存在すると仮定します。 Lean：`intro h`\n4. 仮定を分解し、必要な証人や条件を取り出す。 全単射を取り出します。 Lean：`rcases h with ⟨e⟩`\n5. 得られた証明を現在の結論に適用する。 逆向きの単射が存在すれば実数は可算になり矛盾します。 Lean：`exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)`"
