import Game.Topics.Relations

World "Relations"
Level 27
Title "補充演習：厳密な大小関係は反射的でない"

Introduction "
第12問で扱った `≤` と、整数上の `<` を比べます。どの整数も自分自身より小さい、という主張を否定するには何を示せばよいでしょうか。
"

/-- 補充演習：厳密な大小関係は反射的でない。 -/
Statement : ¬ TextII.RelRefl TextII.lessRel := by
  Hint "反射性が成立すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "全称命題の形に展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelRefl at {h}`"
  unfold TextII.RelRefl at h
  Hint (strict := true) "反例にする整数を一つ選びましょう。反射性をその整数に使うと何が従いますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 : TextII.lessRel 0 0 := {h} 0`"
  have h0 : TextII.lessRel 0 0 := h 0
  Hint "得られた関係を、自分自身と比べる不等式に読み替えましょう。"
  Hint (hidden := true) "入力例　`change (0 : ℤ) < 0 at {h0}`"
  change (0 : ℤ) < 0 at h0
  Hint "選んだ整数がそれ自身より小さいという仮定を、数値計算で否定しましょう。"
  Hint (hidden := true) "入力例　`norm_num at {h0}`"
  norm_num at h0

NewTheorem TextII.evenDiffTrans

Conclusion "
### 紙の証明
反射性を仮定すると、すべての整数が自分自身より小さいことになります。例えば 0 を代入すると `0 < 0` となり、矛盾します。反射性はすべての元についての主張なので、この一例で否定できます。
"
