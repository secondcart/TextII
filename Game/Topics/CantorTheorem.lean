import Game.Topics.UncountableSets
import Mathlib.Data.Fintype.Powerset

open Set

universe cantorU

namespace TextII
set_option autoImplicit false

def cantorDiagonal {α : Type*} (f : α → Set α) : Set α :=
  {a | a ∉ f a}

theorem cantorMemDiagonal {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  rfl

theorem cantorNegOfIff (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  intro hp
  have hn : ¬ P := h.mp hp
  exact hn hp

theorem cantorNotIffNot (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := TextII.cantorNegOfIff P h
  have hp : P := h.mpr hn
  exact hn hp

theorem cantorDiagonalNe {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  intro h
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  rw [← h] at hi
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

theorem cantorMissingRange {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  intro h
  rcases h with ⟨a, ha⟩
  exact TextII.cantorDiagonalNe f a ha.symm

theorem cantorNoSurj {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  exact TextII.cantorDiagonalNe f d hd.symm

def cantorSingleton {α : Type*} (a : α) : Set α :=
  {a}

theorem cantorSingletonMem {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  exact Set.mem_singleton_iff.mpr rfl

theorem cantorSingletonInj {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  intro a b h
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  rw [h] at ha
  exact Set.mem_singleton_iff.mp ha

def cantorSingletonEmbedding (α : Type*) : α ↪ Set α where
  toFun := TextII.cantorSingleton
  inj' := TextII.cantorSingletonInj

theorem cantorSizeLE (α : Type*) : TextII.SizeLE α (Set α) := by
  exact ⟨TextII.cantorSingletonEmbedding α⟩

theorem cantorNoEquiv (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

theorem cantorStrict (α : Type*) : TextII.SizeLT α (Set α) := by
  constructor
  exact TextII.cantorSizeLE α
  exact TextII.cantorNoEquiv α

theorem cantorEmptyPowerUnique (S : Set Empty) : S = ∅ := by
  ext x
  cases x

inductive CantorThree where
  | one
  | two
  | three
  deriving DecidableEq

def cantorThreeMap : CantorThree → Set CantorThree
  | .one => {.one, .two}
  | .two => ∅
  | .three => {.one, .three}

theorem cantorThreeDiagonal : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  ext x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

theorem cantorNoGreatestSize (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  exact ⟨Set α, TextII.cantorStrict α⟩

theorem cantorTwoCard : Fintype.card Bool = 2 := by
  decide

theorem cantorTwoPowerCard : Fintype.card (Set Bool) = 4 := by
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

theorem cantorBoolNoEquivByCard : ¬ Nonempty (Bool ≃ Set Bool) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  have h2 := TextII.cantorTwoCard
  have h4 := TextII.cantorTwoPowerCard
  omega

def cantorTwoMap : Bool → Set Bool
  | false => {false, true}
  | true => {false}

theorem cantorBoolDiagonal : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  ext x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

theorem cantorBoolDiagonalNeBoth : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  constructor
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

noncomputable def cantorDecode {α : Type*} (i : Set α → α) (x : α) : Set α := by
  classical
  exact if h : ∃ S : Set α, i S = x then Classical.choose h else ∅

theorem cantorDecodeOutside {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  unfold TextII.cantorDecode
  rw [dite_eq_right hx]

theorem cantorDecodeEncode {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  unfold TextII.cantorDecode
  rw [dite_eq_left hex]
  apply hi
  exact Classical.choose_spec hex

theorem cantorDecodeSurj {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  intro S
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

theorem cantorNoReverseInj {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  have hs := TextII.cantorDecodeSurj i hi
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

theorem cantorNoReverseEmbedding (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoReverseInj e e.injective

end TextII

/--
`TextII.cantorDiagonal f = {a | a ∉ f a}`

`f : α → Set α` の各行 `f a` で、行番号 `a` 自身の所属を反転します。`a ∈ TextII.cantorDiagonal f` が目標なら、`a ∉ f a` を示します。
-/
DefinitionDoc TextII.cantorDiagonal as "TextII.cantorDiagonal"

/--
`TextII.cantorSingleton a = {a}`

元 `a : α` を一点集合に送る写像です。`x ∈ TextII.cantorSingleton a` は `Set.mem_singleton_iff` で `x = a` と読み替えられます。
-/
DefinitionDoc TextII.cantorSingleton as "TextII.cantorSingleton"

/--
`TextII.cantorSingletonEmbedding α : α ↪ Set α`

`TextII.cantorSingleton` とその単射性をまとめた埋め込みです。`⟨TextII.cantorSingletonEmbedding α⟩` は `TextII.SizeLE α (Set α)` の証明になります。
-/
DefinitionDoc TextII.cantorSingletonEmbedding as "TextII.cantorSingletonEmbedding"

/--
`TextII.CantorThree : Type`

三つの値 `TextII.CantorThree.one`、`TextII.CantorThree.two`、`TextII.CantorThree.three` だけを持つ型です。`x : TextII.CantorThree` に `cases x` を使うと三つの場合に分かれます。
-/
DefinitionDoc TextII.CantorThree as "TextII.CantorThree"

/--
`TextII.cantorThreeMap : TextII.CantorThree → Set TextII.CantorThree`

入力と出力の対応は `one ↦ {one, two}`、`two ↦ ∅`、`three ↦ {one, three}` です。`cases x` で入力を決めると、`simp [TextII.cantorThreeMap]` でその行の所属を調べられます。
-/
DefinitionDoc TextII.cantorThreeMap as "TextII.cantorThreeMap"

/--
`TextII.cantorTwoMap : Bool → Set Bool`

`TextII.cantorTwoMap false = {false, true}`、`TextII.cantorTwoMap true = {false}` です。行番号 `b` がその行に入るかは `b ∈ TextII.cantorTwoMap b` で表します。
-/
DefinitionDoc TextII.cantorTwoMap as "TextII.cantorTwoMap"

/--
`TextII.cantorDecode i x = if h : ∃ S, i S = x then Classical.choose h else ∅`

`i : Set α → α` の原像があれば一つ選び、なければ空集合を返します。`unfold TextII.cantorDecode` の後、存在の証明 `h` があれば `rw [dite_eq_left h]`、存在しない証明 `hn` があれば `rw [dite_eq_right hn]` を使います。判定に古典論理、原像の取り出しに古典的選択を使います。
-/
DefinitionDoc TextII.cantorDecode as "TextII.cantorDecode"

/--
`Fintype.card_set : Fintype.card (Set α) = 2 ^ Fintype.card α`

`[Fintype α]` のもとで、各元を含めるかどうかの二通りを掛け合わせます。`rw [Fintype.card_set]` で部分集合の個数を元の型の要素数で表せます。
-/
TheoremDoc Fintype.card_set as "Fintype.card_set"

/--
`TextII.cantorMemDiagonal f a : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a`

`f : α → Set α` の対角集合への所属を `rw [TextII.cantorMemDiagonal]` で書き換えれば、同じ `a` を行と列の両方に使う条件が現れます。
-/
TheoremDoc TextII.cantorMemDiagonal as "TextII.cantorMemDiagonal"

/--
`TextII.cantorNegOfIff P : (P ↔ ¬ P) → ¬ P`

`h : P ↔ ¬ P` と `hp : P` があれば、`h.mp hp` は `¬ P` です。`TextII.cantorNegOfIff P h` はこの順方向だけで得られる否定です。
-/
TheoremDoc TextII.cantorNegOfIff as "TextII.cantorNegOfIff"

/--
`TextII.cantorNotIffNot P : ¬ (P ↔ ¬ P)`

`h : P ↔ ¬ P` に対して `TextII.cantorNotIffNot P h` で矛盾を得ます。順方向から `¬ P` を作り、逆方向で `P` を得るので、排中律は要りません。
-/
TheoremDoc TextII.cantorNotIffNot as "TextII.cantorNotIffNot"

/--
`TextII.cantorDiagonalNe f a : TextII.cantorDiagonal f ≠ f a`

`a` の所属を比べると両辺は一致しません。`ha : f a = TextII.cantorDiagonal f` は向きが逆なので、`TextII.cantorDiagonalNe f a ha.symm` と使います。
-/
TheoremDoc TextII.cantorDiagonalNe as "TextII.cantorDiagonalNe"

/--
`TextII.cantorMissingRange f : TextII.cantorDiagonal f ∉ Set.range f`

`f : α → Set α` が出力できない部分集合を一つ指定しています。`ha : f a = TextII.cantorDiagonal f` があれば、`TextII.cantorMissingRange f ⟨a, ha⟩` が矛盾です。
-/
TheoremDoc TextII.cantorMissingRange as "TextII.cantorMissingRange"

/--
`TextII.cantorNoSurj f : ¬ Function.Surjective f`

任意の `f : α → Set α` に対する全射の否定です。`hf : Function.Surjective f` に `TextII.cantorNoSurj f hf` を使えば矛盾します。`α` が空でも使えます。
-/
TheoremDoc TextII.cantorNoSurj as "TextII.cantorNoSurj"

/--
`TextII.cantorSingletonMem a : a ∈ TextII.cantorSingleton a`

`have ha := TextII.cantorSingletonMem a` で所属を記録します。一点集合どうしの等式で `ha` を書き換えると、もう一方の集合にも `a` が属すると分かります。
-/
TheoremDoc TextII.cantorSingletonMem as "TextII.cantorSingletonMem"

/--
`TextII.cantorSingletonInj (α := α) : Function.Injective (TextII.cantorSingleton (α := α))`

`h : TextII.cantorSingleton a = TextII.cantorSingleton b` なら、`TextII.cantorSingletonInj h` は `a = b` の証明です。
-/
TheoremDoc TextII.cantorSingletonInj as "TextII.cantorSingletonInj"

/--
`TextII.cantorSizeLE α : TextII.SizeLE α (Set α)`

`a ↦ {a}` という単射があるので、`α` の濃度は部分集合全体の濃度以下です。`TextII.SizeLT α (Set α)` の最初の条件に使えます。
-/
TheoremDoc TextII.cantorSizeLE as "TextII.cantorSizeLE"

/--
`TextII.cantorNoEquiv α : ¬ Nonempty (α ≃ Set α)`

全単射 `e : α ≃ Set α` があれば `e.surjective` が対角線論法に反します。`TextII.cantorNoEquiv α` は `¬ TextII.SameSize α (Set α)` にも使えます。
-/
TheoremDoc TextII.cantorNoEquiv as "TextII.cantorNoEquiv"

/--
`TextII.cantorStrict α : TextII.SizeLT α (Set α)`

一点集合への単射と全単射の不存在を合わせた Cantor の定理です。`TextII.cantorStrict (Set α)` とすると、部分集合全体とその冪集合を比較できます。
-/
TheoremDoc TextII.cantorStrict as "TextII.cantorStrict"

/--
`TextII.cantorEmptyPowerUnique S : S = ∅`

`S : Set Empty` には元の候補がありません。`rw [TextII.cantorEmptyPowerUnique S]` でこの型の任意の部分集合を空集合に置き換えられます。
-/
TheoremDoc TextII.cantorEmptyPowerUnique as "TextII.cantorEmptyPowerUnique"

/--
`TextII.cantorThreeDiagonal : TextII.cantorDiagonal TextII.cantorThreeMap = {TextII.CantorThree.two}`

`rw [TextII.cantorThreeDiagonal]` で三行の対角集合を一点集合に置き換えます。自分の行に入らない行番号は `two` だけです。
-/
TheoremDoc TextII.cantorThreeDiagonal as "TextII.cantorThreeDiagonal"

/--
`TextII.cantorNoGreatestSize α : ∃ β : Type cantorU, TextII.SizeLT α β`

`α : Type cantorU` に対して `rcases TextII.cantorNoGreatestSize α with ⟨β, hβ⟩` とすれば、同じ宇宙レベルで濃度が真に大きい型を取れます。
-/
TheoremDoc TextII.cantorNoGreatestSize as "TextII.cantorNoGreatestSize"

/--
`TextII.cantorTwoCard : Fintype.card Bool = 2`

`Bool` の元は `false` と `true` の二つです。`rw [TextII.cantorTwoCard]` で指数に現れる要素数も書き換えられます。
-/
TheoremDoc TextII.cantorTwoCard as "TextII.cantorTwoCard"

/--
`TextII.cantorTwoPowerCard : Fintype.card (Set Bool) = 4`

`Bool` の二つの元を独立に入れるかどうか決めると四通りです。`rw [TextII.cantorTwoPowerCard] at h` で仮定 `h` に現れる部分集合の個数を数値に直せます。
-/
TheoremDoc TextII.cantorTwoPowerCard as "TextII.cantorTwoPowerCard"

/--
`TextII.cantorBoolNoEquivByCard : ¬ Nonempty (Bool ≃ Set Bool)`

`e : Bool ≃ Set Bool` に対する `Fintype.card_congr e` は `2 = 4` を導きます。`TextII.cantorBoolNoEquivByCard ⟨e⟩` はこの数え上げによる矛盾です。
-/
TheoremDoc TextII.cantorBoolNoEquivByCard as "TextII.cantorBoolNoEquivByCard"

/--
`TextII.cantorBoolDiagonal : TextII.cantorDiagonal TextII.cantorTwoMap = {true}`

`rw [TextII.cantorBoolDiagonal]` で、二行の対角集合への所属を `{true}` への所属に直せます。
-/
TheoremDoc TextII.cantorBoolDiagonal as "TextII.cantorBoolDiagonal"

/--
`TextII.cantorBoolDiagonalNeBoth : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true`

`TextII.cantorBoolDiagonalNeBoth.1` は `false` の行との不一致、`TextII.cantorBoolDiagonalNeBoth.2` は `true` の行との不一致を与えます。
-/
TheoremDoc TextII.cantorBoolDiagonalNeBoth as "TextII.cantorBoolDiagonalNeBoth"

/--
`TextII.cantorDecodeOutside i x : (¬ ∃ S, i S = x) → TextII.cantorDecode i x = ∅`

`i : Set α → α` が `x` を符号として使っていないことを `hx` で示せば、`rw [TextII.cantorDecodeOutside i x hx]` で復号結果を空集合にできます。
-/
TheoremDoc TextII.cantorDecodeOutside as "TextII.cantorDecodeOutside"

/--
`TextII.cantorDecodeEncode i : Function.Injective i → ∀ S, TextII.cantorDecode i (i S) = S`

`hi : Function.Injective i` のもとで `TextII.cantorDecodeEncode i hi S` が復元の等式です。単射性により、選んだ原像が `S` に決まります。
-/
TheoremDoc TextII.cantorDecodeEncode as "TextII.cantorDecodeEncode"

/--
`TextII.cantorDecodeSurj i : Function.Injective i → Function.Surjective (TextII.cantorDecode i)`

`hi : Function.Injective i` があれば `TextII.cantorDecodeSurj i hi S` は、復号すると `S` になる符号の存在を示します。
-/
TheoremDoc TextII.cantorDecodeSurj as "TextII.cantorDecodeSurj"

/--
`TextII.cantorNoReverseInj i : ¬ Function.Injective i`

`i : Set α → α` と単射性の証明 `hi` から `TextII.cantorNoReverseInj i hi` で矛盾を得ます。単射なら復号写像が `α` から `Set α` への全射になるからです。
-/
TheoremDoc TextII.cantorNoReverseInj as "TextII.cantorNoReverseInj"

/--
`TextII.cantorNoReverseEmbedding α : ¬ TextII.SizeLE (Set α) α`

`e : Set α ↪ α` があれば `TextII.cantorNoReverseEmbedding α ⟨e⟩` が矛盾です。埋め込みの持つ `e.injective` が逆向きの単射の不存在に反します。
-/
TheoremDoc TextII.cantorNoReverseEmbedding as "TextII.cantorNoReverseEmbedding"
