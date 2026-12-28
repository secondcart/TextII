import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 12
Title "同値類の等号と同値関係"

Introduction "
同値関係 `r` で二つの類が一致するとき、代表元どうしについて何が言えますか。逆向きには、片方の類に入る元をもう片方へ移すために、同値関係の性質を選びましょう。
"

/-- 同値類の等号と同値関係。 -/
Statement {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  Hint "類の等号から始める向きと、代表元の関係から始める向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "二つの類が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "反射性を使い、一つ目の代表元が自分の類に入ることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} ∈ TextII.eqClass {r} {a} := {hr}.refl {a}`"
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  Hint "類の等号で所属先を置き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {ha}`"
  rw [h] at ha
  Hint "二つ目の類への所属を、代表元どうしの関係として読みます。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha
  Hint "逆に、代表元どうしが関係すると仮定します。"
  Hint (hidden := true) "入力例　`intro hab`"
  intro hab
  Hint "集合の外延性を使い、各元の所属を比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "二つの類を両方向にたどります。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "一つ目の類に入ると仮定します。"
  Hint (hidden := true) "入力例　`intro hxa`"
  intro hxa
  Hint "代表元の間の関係を推移性でつなぎます。"
  Hint (hidden := true) "入力例　`exact {hr}.trans {hxa} {hab}`"
  exact hr.trans hxa hab
  Hint "二つ目の類に入ると仮定します。"
  Hint (hidden := true) "入力例　`intro hxb`"
  intro hxb
  Hint "代表元の間の関係を対称性で逆にし、推移性でつなぎます。"
  Hint (hidden := true) "入力例　`exact {hr}.trans {hxb} ({hr}.symm {hab})`"
  exact hr.trans hxb (hr.symm hab)

NewTheorem TextII.imagePreimageIffSurjective

Conclusion "
### 紙の証明
反射性により `a` は自分の類に入ります。二つの類が等しければ `a` は `b` の類にも入るので `r a b` です。逆に `r a b` なら、推移性により `r x a` から `r x b` が従います。対称性で `r b a` を得れば逆向きも従うので、二つの類は等しくなります。
"
