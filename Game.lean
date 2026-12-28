import Game.Levels.Propositions
import Game.Levels.Connectives
import Game.Levels.Implications
import Game.Levels.Quantifiers
import Game.Levels.Inference
import Game.Levels.Sets
import Game.Levels.SetOperations
import Game.Levels.SetFamilies
import Game.Levels.PowersetsProducts
import Game.Levels.Relations
import Game.Levels.EquivalenceRelations
import Game.Levels.OrderRelations
import Game.Levels.Maps
import Game.Levels.Bijections
import Game.Levels.ImagesPreimages
import Game.Levels.CompositionQuotients
import Game.Levels.FiniteInfinite
import Game.Levels.CardinalityBijections
import Game.Levels.CountableSets
import Game.Levels.UncountableSets
import Game.Levels.CantorTheorem
import Game.Levels.NaiveSetTheory
import Game.Levels.ZFCAxioms
import Game.Levels.ChoiceAxiom
import Game.Levels.NaturalConstruction
import Game.Levels.NumberConstruction
import Game.Levels.StructureIsomorphisms
import Game.Levels.BasicExercises
import Game.Levels.AdvancedExercises

Title "Lean 4で学ぶ集合・論理・数学基礎"
Introduction "
### 証明を始める前に
このゲームは『Lean 4で学ぶ数学の証明』（TextI）の続編です。命題の読み方から始め、集合や写像を使って無限の大きさを比べます。前作で学んだ `intro` や `exact` も最初の回で復習します。教科書の参照は必要ありません。

### 一手ずつ進める
1. 画面の `⊢` の右がゴール、その上が使える変数と仮定です。最初に、何が分かれば証明が終わるか考えます。
2. Chat に方針が表示されます。手が止まったら Next hint を押すと、その段階での入力例を読めます。入力例のバッククォートは不要です。
3. Typewriter に一行ずつ入力し、Execute で実行します。複数のゴールがあるときは先頭から順に進めます。途中で付けた名前が違う場合は画面の名前に合わせてください。自分で `have` を加えても、多くの場面でヒントを読めます。途中の仮定で手順を区別する箇所では、ヒントが一時的に出ないことがあります。
4. クリア後に、証明を紙の上でも説明できるか振り返ってみましょう。

### 学ぶ順番を選ぶ
第9回から関係と写像に分かれます。第11回と第14回を終えると第16回で合流し、第18回のあとに Cantor の定理（第21回）へ直接進めます。可算性を学ぶなら第19回から第20回へ進みましょう。第20回からは第28回を経ずに第29回「発展演習：可算性と濃度」に進めます。複数の線が上から入る回では、それぞれの前提を先に終えてください。

地図の大きな丸を押すと、その回の導入か続きの問題を開けます。小さな丸は各問です。回名が読みづらいときは、[学習ルートと各回へのリンク](https://github.com/secondcart/TextII/blob/main/docs/curriculum.md#各回と前提) で、前提を終えた回を選んでください。
"
Conclusion "全29回を学び終えました。集合の等号を元で調べる方法、写像の性質から大きさを比べる方法、対角線で反例を作る方法を、別の例にも使ってみましょう。"
Info "Chat で方針を読み、Next hint で入力例を確認できます。Tactics と Theorems には使える操作や定理が表示されます。"
Languages "ja"
CaptionShort "命題・論理・集合をLean 4で学ぶ"
CaptionLong "命題の読み方から始めて、集合と写像、無限集合の濃度、ZFC と選択公理、数の構成を学びます。最後に、実数平面と直線の濃度が等しいことを Lean 4 で証明します。"

Dependency Propositions → Connectives
Dependency Connectives → Implications
Dependency Implications → Quantifiers
Dependency Quantifiers → Inference
Dependency Inference → Sets
Dependency Sets → SetOperations
Dependency SetOperations → SetFamilies
Dependency SetFamilies → PowersetsProducts
Dependency PowersetsProducts → Relations
Dependency Relations → EquivalenceRelations
Dependency Relations → OrderRelations
Dependency PowersetsProducts → Maps
Dependency Maps → Bijections
Dependency OrderRelations → ImagesPreimages
Dependency Bijections → ImagesPreimages
Dependency EquivalenceRelations → CompositionQuotients
Dependency Bijections → CompositionQuotients
Dependency CompositionQuotients → FiniteInfinite
Dependency FiniteInfinite → CardinalityBijections
Dependency CardinalityBijections → CountableSets
Dependency CountableSets → UncountableSets
Dependency CardinalityBijections → CantorTheorem
Dependency CantorTheorem → NaiveSetTheory
Dependency NaiveSetTheory → ZFCAxioms
Dependency CountableSets → ChoiceAxiom
Dependency ZFCAxioms → NaturalConstruction
Dependency ImagesPreimages → NumberConstruction
Dependency UncountableSets → NumberConstruction
Dependency NaturalConstruction → NumberConstruction
Dependency OrderRelations → StructureIsomorphisms
Dependency CountableSets → StructureIsomorphisms
Dependency NumberConstruction → BasicExercises
Dependency StructureIsomorphisms → BasicExercises
Dependency UncountableSets → AdvancedExercises

MakeGame
