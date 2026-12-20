-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad.Except (MonadError, throwError)
import Data.Bifunctor (bimap)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Syntax
import Types
import MetaUtils (todo)


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.

equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam name body -> do
    a <- fresh
    b <- fresh
    let new_env = Env (Map.insert name a types)
    body_eqs <- equations new_env body b
    pure ((expected, a :-> b) : body_eqs)
  App f x -> do
    a <- fresh
    f_eqs <- equations env f (a :-> expected)
    x_eqs <- equations env x a
    pure (f_eqs ++ x_eqs)
  If cond then_expr else_expr -> do
    cond_eqs <- equations env cond TBool
    then_eqs <- equations env then_expr expected
    else_eqs <- equations env else_expr expected
    pure (cond_eqs ++ then_eqs ++ else_eqs)


-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.

unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify t1 t2
    | t1 == t2 = pure mempty
unify (TVar name) ty
    | Set.member name (freeTVars ty) = throwError "бесконечный тип"
    | otherwise = pure (substTyOf [(name, ty)])
unify ty (TVar name) = unify (TVar name) ty
unify (a :-> b) (c :-> d) = do
    s1 <- unify b d
    s2 <- unify (appSubstTy s1 a) (appSubstTy s1 c)
    pure (s2 <> s1)
unify t1 t2 = throwError ("несовместимые типы: " <> show t1 <> " и " <> show t2)


-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.

solve :: MonadError String m => [Equation] -> m SubstTy
solve [] = pure mempty
solve ((t1, t2) : rest) = do
    s1 <- unify t1 t2
    let new_rest = map (bimap (appSubstTy s1) (appSubstTy s1)) rest
    s2 <- solve new_rest
    pure (s2 <> s1)


-- 1.4. Главный тип замкнутого терма.
--
-- Найдите главный тип замкнутого терма, применив решение системы ограничений
-- к типу корня. Если у терма нет типа, верните ошибку.

inferClosed :: Expr -> Either String Ty
inferClosed term = runInfer do
    a <- fresh
    eqs <- equations (envOf []) term a
    s <- solve eqs
    pure (appSubstTy s a)