import Game.Topics.Inference

World "Inference"
Level 21
Title "誤った推論：前件否定の反例"

Introduction "
`P → Q` と `¬ P` から `¬ Q` を導く推論を**前件否定**といいます。第13問の後件否定と比べ、どちらの命題を否定して出発するかを確かめましょう。

この推論に対する反例を探します。否定を表す `¬ A` は `A → False` と読めることを思い出してください。
"

/-- 誤った推論：前件否定の反例。 -/
Statement : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  Hint "前件否定がどんな二つの命題に対しても使えると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの前提を満たし、推論の結論が成り立たない行はどれでしょうか。第14問と同じ要領で、その行を全称仮定に指定します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h} False True`"
  apply h False True
  Hint "最初の前提は含意です。矢印の左側を仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "この含意の後件には、仮定を使わずに渡せる証明があります。"
  Hint (hidden := true) "入力例　`exact True.intro`"
  exact True.intro
  Hint "次は前件の否定です。否定の定義に従い、否定したい命題を仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "今受け取った仮定と、矛盾を表すゴールを見比べてください。"
  Hint (hidden := true) "入力例　`exact {hf}`"
  exact hf
  Hint (strict := true) "推論から得られる後件の否定と矛盾するように、後件そのものを示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact True.intro`"
  exact True.intro

Conclusion "
### 紙の証明
`P` を偽、`Q` を真とします。`P → Q` と `¬ P` はどちらも真ですが、結論の `¬ Q` は偽です。したがって前件否定は一般には使えません。

例えば、4 の倍数が必ず偶数でも、4 の倍数でない数が奇数とは限りません。6 が反例です。

Lean では `apply h False True` によって、含意と前件の否定を示し、さらに後件の証明を渡すことになります。`¬ False` は `False → False` なので、二つ目の前提は受け取った仮定をそのまま返せば示せます。最後の一手は、得られた `¬ True` を `True.intro` に適用して矛盾を作るためです。

### 紙で考える課題
`P`、`Q`、`P → Q`、`¬ P`、`¬ Q`、`(P → Q) ∧ ¬ P`、`((P → Q) ∧ ¬ P) → ¬ Q` の7列で真理値表を作ってください。第14問の表と比べて反例の行は同じですか。二つの推論で、二番目の前提と結論はどう違いますか。
"
