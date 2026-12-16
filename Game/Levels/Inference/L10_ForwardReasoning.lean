import Game.Topics.Inference

World "Inference"
Level 10
Title "前件肯定：前向き推論"

Introduction "
第9問と同じ命題を、あえて別の方法で解きます。`apply hpq at hp` は仮定 hp に含意 hpq を適用します。この単純な例では hp : P が hp : Q に置き換わり、ゴール Q は変わりません。
"

/-- 前件肯定：前向き推論。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  Hint (strict := true) "今度は手元の情報を先に進めます。P の証明を含意に通し、同じ名前の仮定の中身を Q に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hpq} at {hp}`"
  apply hpq at hp
  Hint (strict := true) "仮定の名前は同じでも、型はすでに Q です。現在の目標に使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

Conclusion "
### 証明を振り返る
P の証明に含意を適用すると Q の証明に変わります。仮定欄で同じ名前が残っていても、それがどの命題の証明であるかは変わりました。
"
