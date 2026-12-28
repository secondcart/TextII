import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 31
Title "冪集合への全射がなければ全単射もない"

Introduction "
第21回で、どんな型からもその冪集合への全射は作れないと分かりました。`α ≃ Set α` の元が一つあると、どこで矛盾するでしょうか。全単射の不存在を直接述べる定理は使わず、全射の不存在を使いましょう。
"

/-- 冪集合への全射がなければ全単射もない。 -/
Statement (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  Hint "冪集合への全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "`Nonempty` の中から全単射を一つ取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "第21回第8問の `TextII.cantorNoSurj` に、取り出した写像とその全射性を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNoSurj {e} {e}.surjective`"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.finiteInfiniteBits
DisabledTheorem TextII.cantorNoEquiv

Conclusion "
### 紙の証明
`α` と `Set α` の間に全単射があれば、それは特に `α` から `Set α` への全射です。しかし、どの写像にもその像から漏れる対角集合があるので、全射は存在しません。したがって全単射も存在しません。
"
