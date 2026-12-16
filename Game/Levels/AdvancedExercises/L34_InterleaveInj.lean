import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 34
Title "無限列の交互配置は単射"

Introduction "順序対の外延性と関数の外延性を組み合わせます。"

/-- 無限列の交互配置は単射。 -/
Statement : Function.Injective TextII.interleave := by
  Hint "配置結果が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro p q h`。変数名は画面に合わせてください。"
  intro p q h
  Hint "順序対の等号を二つの成分の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Prod.ext`。変数名は画面に合わせてください。"
  apply Prod.ext
  Hint "第一の列を関数の外延性で比較します。"
  Hint (hidden := true) "入力例：`funext n`。変数名は画面に合わせてください。"
  funext n
  Hint (strict := true) "偶数添字での等号を得ます。"
  Hint (hidden := true) "入力例：`have he : TextII.interleave p (2 * n) = TextII.interleave q (2 * n) := congrArg (fun s : TextII.BitSeq => s (2 * n)) h`。変数名は画面に合わせてください。"
  have he : TextII.interleave p (2 * n) = TextII.interleave q (2 * n) := congrArg (fun s : TextII.BitSeq => s (2 * n)) h
  Hint "第一の列に戻します。"
  Hint (hidden := true) "入力例：`rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he`。変数名は画面に合わせてください。"
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  Hint "得られた成分の等号を使います。"
  Hint (hidden := true) "入力例：`exact he`。変数名は画面に合わせてください。"
  exact he
  Hint "第二の列も関数の外延性で比較します。"
  Hint (hidden := true) "入力例：`funext n`。変数名は画面に合わせてください。"
  funext n
  Hint (strict := true) "奇数添字での等号を得ます。"
  Hint (hidden := true) "入力例：`have he : TextII.interleave p (2 * n + 1) = TextII.interleave q (2 * n + 1) := congrArg (fun s : TextII.BitSeq => s (2 * n + 1)) h`。変数名は画面に合わせてください。"
  have he : TextII.interleave p (2 * n + 1) = TextII.interleave q (2 * n + 1) := congrArg (fun s : TextII.BitSeq => s (2 * n + 1)) h
  Hint "第二の列に戻します。"
  Hint (hidden := true) "入力例：`rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he`。変数名は画面に合わせてください。"
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  Hint "成分の等号が目標です。"
  Hint (hidden := true) "入力例：`exact he`。変数名は画面に合わせてください。"
  exact he

NewTheorem TextII.interleaveOdd

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 配置結果が等しいと仮定します。 Lean：`intro p q h`\n2. 結論を導く定理の前提を新たな目標とする。 順序対の等号を二つの成分の等号に帰着します。 Lean：`apply Prod.ext`\n3. 任意の入力での値の一致を示す。 第一の列を関数の外延性で比較します。 Lean：`funext n`\n4. 後で利用する中間結果を証明する。 偶数添字での等号を得ます。 Lean：`have he : TextII.interleave p (2 * n) = TextII.interleave q (2 * n) := congrArg (fun s : TextII.BitSeq => s (2 * n)) h`\n5. 等式または同値を用いて書き換える。 第一の列に戻します。 Lean：`rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he`\n6. 得られた証明を現在の結論に適用する。 得られた成分の等号を使います。 Lean：`exact he`\n7. 任意の入力での値の一致を示す。 第二の列も関数の外延性で比較します。 Lean：`funext n`\n8. 後で利用する中間結果を証明する。 奇数添字での等号を得ます。 Lean：`have he : TextII.interleave p (2 * n + 1) = TextII.interleave q (2 * n + 1) := congrArg (fun s : TextII.BitSeq => s (2 * n + 1)) h`\n9. 等式または同値を用いて書き換える。 第二の列に戻します。 Lean：`rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he`\n10. 得られた証明を現在の結論に適用する。 成分の等号が目標です。 Lean：`exact he`"
