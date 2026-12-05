# frozen_string_literal: true

module Lydite
  module Generated; end

  module Runtime
    extend self

    class Error < StandardError; end
    class Panic < Error; end
    class Unreachable < Error; end
    class SorryError < Error; end
    class MissingExtern < Error; end

    class Ctor
      attr_accessor :tag
      attr_reader :objs, :scalars

      def initialize(tag, objs)
        @tag = tag
        @objs = objs
        @scalars = {}
      end

      def ==(other)
        other.is_a?(Ctor) && tag == other.tag && objs == other.objs && scalars == other.scalars
      end
      alias eql? ==

      def hash = [tag, objs, scalars].hash

      def inspect = "#<ctor #{tag} #{objs.inspect}#{scalars.empty? ? "" : " #{scalars.inspect}"}>"
    end

    Closure = Struct.new(:fn, :arity, :fixed)

    def tag(x) = x.is_a?(Integer) ? x : x.tag

    def apply(f, *args)
      all = f.fixed + args
      return Closure.new(f.fn, f.arity, all) if all.size < f.arity
      return f.fn.call(*all) if all.size == f.arity

      apply(f.fn.call(*all.first(f.arity)), *all.drop(f.arity))
    end

    def require_externs!(*names)
      missing = names.reject { |n| respond_to?(n) }
      raise MissingExtern, "unsupported externs: #{missing.join(", ")}" unless missing.empty?
    end

    def lean_panic_fn_borrowed(_default, msg) = raise(Panic, msg)
    def lean_panic_fn(default, msg) = lean_panic_fn_borrowed(default, msg)
    def lean_sorry(_) = raise(SorryError, "executed sorry")
  end
end

require_relative "runtime/list"
require_relative "runtime/nat"
require_relative "runtime/bool"
require_relative "runtime/array"
require_relative "runtime/string"
