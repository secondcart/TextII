import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 12
Title "順序対の等号と成分の等号"

Introduction "
順序対が等しいことは、対応する二成分がそれぞれ等しいことと同値です。`congrArg f h` は等号 h の両辺に関数 f を適用します。`Prod.fst` と `Prod.snd` はそれぞれ第一成分と第二成分を取り出す関数です。逆向きでは、二成分の等号から組全体の等号を作る `Prod.ext` を使います。
"

/-- 順序対の等号と成分の等号。 -/
Statement {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  Hint "同値を二方向に分けます。最初は `({a}, {b}) = ({c}, {d}) → {a} = {c} ∧ {b} = {d}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "順序対の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの成分の等号を別々に証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第一成分を取り出す関数を {h} の両辺に適用します。"
  Hint (hidden := true) "入力例　`exact congrArg Prod.fst {h}`"
  exact congrArg Prod.fst h
  Hint "第二成分を取り出す関数を {h} の両辺に適用します。"
  Hint (hidden := true) "入力例　`exact congrArg Prod.snd {h}`"
  exact congrArg Prod.snd h
  Hint "逆方向では成分ごとの等号が仮定です。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "連言を二つの等号に分解します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hac, hbd⟩`"
  rcases h with ⟨hac, hbd⟩
  Hint "順序対の等号を、対応する二成分の等号に帰着しましょう。"
  Hint (hidden := true) "入力例　`apply Prod.ext`"
  apply Prod.ext
  Hint "第一成分の等号はすでに得られています。"
  Hint (hidden := true) "入力例　`exact {hac}`"
  exact hac
  Hint "第二成分の等号も取り出してあります。"
  Hint (hidden := true) "入力例　`exact {hbd}`"
  exact hbd

NewTheorem congrArg Prod.ext
NewDefinition Prod.fst Prod.snd

Conclusion "
### 証明を振り返る
順序対が等しければ同じ位置の成分は等しく、逆に両成分が一致すれば組全体が一致します。二つの等式を同時に確かめる理由です。
"
