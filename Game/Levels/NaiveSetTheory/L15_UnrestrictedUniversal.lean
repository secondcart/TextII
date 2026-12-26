import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 15
Title "すべての対象を含む普遍集合"

Introduction "
第14問で退けた仮定から、別の帰結をたどってみます。どんな条件を指定すれば、一つも取りこぼさずにすべての対象を集められますか。

ここでは仮定から条件を一つ選ぶ手順を追います。普遍集合の存在だけを検討するのは第26問です。
"

/-- すべての対象を含む普遍集合。 -/
Statement {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  Hint (strict := true) "誰にでも成り立つ等式を一つ考えましょう。`{h}` にその条件を指定し、得られた対象と所属条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} (fun x => x = x) with ⟨V, hV⟩`"
  rcases h (fun x => x = x) with ⟨V, hV⟩
  Hint "存在を示す候補として、取り出した `{V}` を使います。"
  Hint (hidden := true) "入力例　`refine ⟨{V}, ?_⟩`"
  refine ⟨V, ?_⟩
  Hint "`{V}` がすべての対象を含むことを示すため、任意の対象を取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "`{hV} {x}` の右辺は反射律で示せます。どちらの向きで所属が得られますか。"
  Hint (hidden := true) "入力例　`exact ({hV} {x}).mpr rfl`"
  exact (hV x).mpr rfl

NewTheorem TextII.unrestrictedGivesUniversal
DisabledTheorem TextII.unrestrictedGivesUniversal

Conclusion "
### 証明を振り返る
`x = x` はどの対象についても成り立ちます。仮定 `h` がこの条件を表す対象 `V` を与えるなら、`V` はすべての対象を含みます。これは無制限な内包を仮定したときの帰結です。
"
